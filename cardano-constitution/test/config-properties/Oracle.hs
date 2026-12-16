{-# LANGUAGE OverloadedStrings #-}

-- | An independent reading of the JSON rules, using exact Haskell arithmetic.
module Oracle
  ( Field (..)
  , Kind (..)
  , Region (..)
  , accepts
  , cuts
  , fieldsByTag
  , regions
  , representative
  , sampleRegion
  ) where

import Control.Monad (unless, when)
import Data.Aeson
import Data.Aeson.Key qualified as Key
import Data.Aeson.KeyMap qualified as KM
import Data.Aeson.Types (Parser)
import Data.List (sortOn)
import Data.Map.Strict qualified as Map
import Data.Ratio (denominator, (%))
import Data.Set qualified as Set
import Test.Tasty.QuickCheck (Gen, chooseInteger)
import Text.Read (readMaybe)

data Kind = IntegralValue | RationalValue | Unrestricted deriving stock (Eq, Show)
data Rule = Minimum Rational | Maximum Rational | Except Rational
data Field = Field
  { fieldName :: String
  , position :: Maybe Int
  , kind :: Kind
  , optional :: Bool
  , rules :: [[Rule]]
  -- ^ Alternatives: a value is accepted if it meets every rule of at least one.
  }

fieldsByTag :: Value -> Parser (Map.Map Integer [Field])
fieldsByTag = withObject "constitution" $ \config -> do
  entries <- traverse field (KM.toList config)
  let grouped = Map.fromListWith (++) [(tag, [f]) | (tag, f) <- entries]
  when (Map.null grouped) $ fail "Empty constitution"
  traverse ordered grouped
  where
    ordered xs = do
      let sorted = sortOn position xs
          indices = map position sorted
      unless (indices == [Nothing] || indices == map Just [0 .. length xs - 1]) $
        fail "Expected a scalar or a contiguous list of components"
      pure sorted

    field (key, value) = do
      let name = Key.toString key
      (tag, index) <- case break (== '[') name of
        (t, "") | Just k <- readMaybe t -> pure (k, Nothing)
        (t, '[' : rest)
          | Just k <- readMaybe t, [(i, "]")] <- reads rest -> pure (k, Just i)
        _ -> fail ("Invalid key " ++ name)
      withObject
        name
        ( \o -> do
            ty <- o .: "type"
            k <- case ty :: String of
              "any" -> pure Unrestricted
              "costMdls" -> pure Unrestricted
              _
                | ty `elem` ["integer", "uint", "uint.size2", "uint.size4", "coin", "epoch_interval"] ->
                    pure IntegralValue
                | ty `elem` ["rational", "unit_interval", "nonnegative_interval"] -> pure RationalValue
                | otherwise -> fail ("Unknown type " ++ ty ++ " in " ++ name)
            opt <- o .:? "optional" .!= False
            description <- o .:? "$comment" .!= name
            predicates <- case k of
              Unrestricted -> pure [[]]
              _ -> o .: "predicates" >>= parseAlternatives
            pure (tag, Field description index k opt predicates)
        )
        value

-- | A plain array is one alternative; @{"anyOf": [array, ...]}@ lists several.
parseAlternatives :: Value -> Parser [[Rule]]
parseAlternatives v@(Array _) = pure <$> alternative v
parseAlternatives (Object o) = do
  unless (all (`elem` ["anyOf", "$comment"]) (KM.keys o)) $
    fail ("Unknown key in predicates " ++ show o)
  alternatives <- o .: "anyOf"
  when (null alternatives) $ fail "Expected at least one anyOf alternative"
  traverse nonEmpty alternatives
  where
    nonEmpty v = do
      rs <- alternative v
      when (null rs) $ fail "Expected a non-empty anyOf alternative"
      pure rs
parseAlternatives v = fail ("Expected an array or an anyOf object, got " ++ show v)

alternative :: Value -> Parser [Rule]
alternative v = parseJSON v >>= traverse parseRule

parseRule :: Value -> Parser Rule
parseRule = withObject "predicate" $ \o -> case KM.toList (KM.delete "$comment" o) of
  [("minValue", v)] -> Minimum <$> number v
  [("maxValue", v)] -> Maximum <$> number v
  [("notEqual", v)] -> Except <$> number v
  _ -> fail ("Unknown or ambiguous predicate " ++ show o)
  where
    number (Object r) = do
      n <- r .: "numerator"
      d <- r .: "denominator"
      if d > 0 then pure (n % d) else fail "Expected a positive denominator"
    number v = fromInteger <$> parseJSON v

accepts :: Field -> Rational -> Bool
accepts f x = any (all matches) (rules f)
  where
    matches (Minimum n) = x >= n
    matches (Maximum n) = x <= n
    matches (Except n) = x /= n

cuts :: Field -> [Rational]
cuts f = Set.toAscList $ Set.fromList $ concatMap points (concat (rules f))
  where
    points (Minimum n) = [n]
    points (Maximum n) = [n]
    points (Except n) = [n]

-- Every predicate has a constant truth value inside each open interval.
data Region = Point Rational | Open (Maybe Rational) (Maybe Rational) deriving stock (Show)

regions :: Field -> [Region]
regions f = filter inhabited (split Nothing (cuts f))
  where
    split lo [] = [Open lo Nothing]
    split lo (x : xs) = Open lo (Just x) : Point x : split (Just x) xs
    inhabited (Open (Just a) (Just b)) = kind f /= IntegralValue || floor a + 1 < (ceiling b :: Integer)
    inhabited (Point x) = kind f /= IntegralValue || denominator x == 1
    inhabited _ = True

representative :: Kind -> Region -> Rational
representative _ (Point n) = n
representative _ (Open Nothing Nothing) = 0
representative _ (Open Nothing (Just hi)) = fromInteger (ceiling hi - 1)
representative _ (Open (Just lo) Nothing) = fromInteger (floor lo + 1)
representative IntegralValue (Open (Just lo) (Just _)) = fromInteger (floor lo + 1)
representative _ (Open (Just lo) (Just hi)) = (lo + hi) / 2

sampleRegion :: Kind -> Region -> Gen Rational
sampleRegion _ (Point x) = pure x
sampleRegion IntegralValue (Open lo hi) = do
  let lower = maybe (min 0 upperAnchor - radius) ((+ 1) . floor) lo
      upperAnchor = maybe 0 ceiling hi
      upper = maybe (max 0 lower + radius) (subtract 1 . ceiling) hi
  fromInteger <$> chooseInteger (lower, upper)
sampleRegion _ (Open lo hi) = do
  d <- chooseInteger (2, 65536)
  case (lo, hi) of
    (Just a, Just b) -> do
      n <- chooseInteger (1, d - 1)
      pure (a + (b - a) * (n % d))
    (Just a, Nothing) -> (a +) . (% d) <$> chooseInteger (1, radius)
    (Nothing, Just b) -> (b -) . (% d) <$> chooseInteger (1, radius)
    (Nothing, Nothing) -> (% d) <$> chooseInteger (-radius, radius)

-- Bound only the sampling window for an unbounded interval.
radius :: Integer
radius = 2 ^ (64 :: Int)
