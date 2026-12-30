{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE TypeOperators #-}

{-| Differential property tests of the Agda implementations of the array builtins
against the Haskell implementations of the same builtins.

The functions under test are the MAlonzo-compiled definitions exported from
@Builtin.Array.Base@ under stable names via @COMPILE GHC@ pragmas. These are the
functions that the Agda CEK machines execute. The reference is the result of
applying the builtin to the same arguments in the Haskell CEK machine. The
conversion of array constants is tested in @test-bytestring@, together with that
of the other constants. -}
module Main (main) where

import Data.Vector.Strict (Vector)
import Data.Vector.Strict qualified as Vector
import MAlonzo.Code.Builtin.Array.Base
import PlutusCore.Builtin (HasTermLevel, ReadKnown)
import PlutusCore.Default (DefaultFun (..), DefaultUni)
import PlutusCore.Evaluation.Machine.ExBudgetingDefaults (defaultCekParametersForTesting)
import PlutusCore.MkPlc (builtin, mkConstant, mkIterAppNoAnn)
import PlutusCore.Name.Unique (Name)
import UntypedPlutusCore.Core.Type (Term (Force))
import UntypedPlutusCore.Evaluation.Machine.Cek (readKnownCek)

import Test.Tasty
import Test.Tasty.QuickCheck

type UTerm = Term Name DefaultUni DefaultFun ()

-- | Evaluate a builtin applied to constants with the Haskell CEK machine.
haskell :: ReadKnown UTerm a => DefaultFun -> [UTerm] -> Maybe a
haskell fun =
  either (const Nothing) Just
    . readKnownCek defaultCekParametersForTesting
    . mkIterAppNoAnn (Force () (builtin () fun))

arg :: HasTermLevel DefaultUni a => a -> UTerm
arg = mkConstant ()

array :: [Integer] -> UTerm
array = arg . Vector.fromList

testProp :: Testable prop => TestName -> prop -> TestTree
testProp s p = testProperty s $ withNumTests 500 p

{-| Mostly valid indices into an array of the given length, but also indices
around its bounds and around the limits of @Int@ and @Word@. -}
index :: Int -> Gen Integer
index len =
  frequency
    [ (30, choose (0, max 0 (n - 1)))
    , (1, choose (-2, n + 2))
    , (1, (+) <$> elements [-(2 ^ e) | e <- exps] <*> choose (-2, n + 2))
    , (1, (+) <$> elements [2 ^ e | e <- exps] <*> choose (-2, n + 2))
    ]
  where
    n = toInteger len
    exps = [63, 64] :: [Int]

builtinTests :: TestTree
builtinTests =
  testGroup
    "compiled Agda vs Haskell"
    [ testProp "lengthOfArray" $ \xs ->
        Just (agdaLengthOfArray () xs) === haskell LengthOfArray [array xs]
    , testProp "listToArray" $ \xs ->
        Just (Vector.fromList (agdaListToArray () xs))
          === (haskell ListToArray [arg xs] :: Maybe (Vector Integer))
    , testProp "indexArray" $ \xs ->
        forAll (index (length xs)) $ \i ->
          agdaIndexArray () xs i === haskell IndexArray [array xs, arg i]
    , testProp "multiIndexArray" $ \xs ->
        forAll (listOf (index (length xs))) $ \is ->
          agdaMultiIndexArray () xs is === haskell MultiIndexArray [array xs, arg is]
    ]

-- | The behaviour at the limit of 1024 indices.
limitTests :: TestTree
limitTests =
  testGroup
    "limit on the number of indices"
    [ testProperty (show n <> " indices") . withNumTests 1 $
        let is = take n (cycle [0 .. 2])
            xs = [10, 20, 30] :: [Integer]
            result = agdaMultiIndexArray () xs is
         in conjoin
              [ result === haskell MultiIndexArray [array xs, arg is]
              , fmap length result === expected
              ]
    | (n, expected) <- [(1023, Just 1023), (1024, Just 1024), (1025, Nothing)]
    ]

main :: IO ()
main = defaultMain $ testGroup "array builtins" [builtinTests, limitTests]
