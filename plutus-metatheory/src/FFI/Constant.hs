{-# LANGUAGE GADTs #-}
{-# LANGUAGE PatternSynonyms #-}

{-| The runtime representation of the constants defined in Agda (@DATA@ in
@Utils@, @Tag@ and @TagCon@ in @RawU@), and conversions to and from the constants
of Plutus Core.

The two representations differ because bytestrings do (see "FFI.ByteString"),
also when they occur inside 'Data', lists, pairs and arrays, and because arrays
are lists in Agda (see @Builtin.Array.Base@). The compiled Agda code only works with the types defined here. Constants are converted when a term
is passed to Agda or back, and @DATA@ also when it is passed to a builtin or a
costing function that is implemented in Haskell. -}
module FFI.Constant
  ( DATA (..)
  , dataToHS
  , dataFromHS
  , Tag (..)
  , TagCon (..)
  , constantToHS
  , constantFromHS
  ) where

import Control.DeepSeq (NFData (..))
import Data.Bifunctor (bimap)
import Data.Text (Text)
import Data.Vector.Strict qualified as Vector
import FFI.ByteString (ByteString, fromHS, toHS)
import PlutusCore.Crypto.BLS12_381.G1 qualified as G1
import PlutusCore.Crypto.BLS12_381.G2 qualified as G2
import PlutusCore.Crypto.BLS12_381.Pairing qualified as Pairing
import PlutusCore.Data (Data (..))
import PlutusCore.Default
  ( DefaultUni (..)
  , Esc
  , Some (..)
  , ValueOf (..)
  , pattern DefaultUniArray
  , pattern DefaultUniList
  , pattern DefaultUniPair
  )
import PlutusCore.Value (Value)

-- | Agda's @DATA@.
data DATA
  = ConstrDATA Integer [DATA]
  | MapDATA [(DATA, DATA)]
  | ListDATA [DATA]
  | IDATA Integer
  | BDATA ByteString
  deriving stock (Eq, Show)

dataToHS :: DATA -> Data
dataToHS (ConstrDATA i ds) = Constr i (map dataToHS ds)
dataToHS (MapDATA ds) = Map (map (bimap dataToHS dataToHS) ds)
dataToHS (ListDATA ds) = List (map dataToHS ds)
dataToHS (IDATA i) = I i
dataToHS (BDATA b) = B (toHS b)

dataFromHS :: Data -> DATA
dataFromHS (Constr i ds) = ConstrDATA i (map dataFromHS ds)
dataFromHS (Map ds) = MapDATA (map (bimap dataFromHS dataFromHS) ds)
dataFromHS (List ds) = ListDATA (map dataFromHS ds)
dataFromHS (I i) = IDATA i
dataFromHS (B b) = BDATA (fromHS b)

-- | Agda's @Tag@, indexed by the type that represents the constant in Agda.
data Tag a where
  TagInteger :: Tag (Esc Integer)
  TagByteString :: Tag (Esc ByteString)
  TagString :: Tag (Esc Text)
  TagBool :: Tag (Esc Bool)
  TagUnit :: Tag (Esc ())
  TagData :: Tag (Esc DATA)
  TagValue :: Tag (Esc Value)
  TagPair :: Tag (Esc a) -> Tag (Esc b) -> Tag (Esc (a, b))
  TagList :: Tag (Esc a) -> Tag (Esc [a])
  TagArray :: Tag (Esc a) -> Tag (Esc [a])
  TagBLS12_381_G1_Element :: Tag (Esc G1.Element)
  TagBLS12_381_G2_Element :: Tag (Esc G2.Element)
  TagBLS12_381_MlResult :: Tag (Esc Pairing.MlResult)

-- | Agda's @TagCon@.
data TagCon where
  TagCon :: Tag (Esc a) -> a -> TagCon

instance Eq TagCon where
  c == d = constantToHS c == constantToHS d

instance Show TagCon where
  showsPrec p = showsPrec p . constantToHS

instance NFData TagCon where
  rnf = rnf . constantToHS

constantToHS :: TagCon -> Some (ValueOf DefaultUni)
constantToHS (TagCon tag x) = case tagToHS tag of
  ToHS uni f -> Some (ValueOf uni (f x))

constantFromHS :: Some (ValueOf DefaultUni) -> TagCon
constantFromHS (Some (ValueOf uni x)) = case tagFromHS uni of
  FromHS tag f -> TagCon tag (f x)

-- | The Plutus Core type corresponding to the Agda type @a@, and the conversion to it.
data ToHS a where
  ToHS :: DefaultUni (Esc b) -> (a -> b) -> ToHS a

tagToHS :: Tag (Esc a) -> ToHS a
tagToHS TagInteger = ToHS DefaultUniInteger id
tagToHS TagByteString = ToHS DefaultUniByteString toHS
tagToHS TagString = ToHS DefaultUniString id
tagToHS TagBool = ToHS DefaultUniBool id
tagToHS TagUnit = ToHS DefaultUniUnit id
tagToHS TagData = ToHS DefaultUniData dataToHS
tagToHS TagValue = ToHS DefaultUniValue id
tagToHS (TagPair s t) = case (tagToHS s, tagToHS t) of
  (ToHS u f, ToHS v g) -> ToHS (DefaultUniPair u v) (bimap f g)
tagToHS (TagList t) = case tagToHS t of
  ToHS u f -> ToHS (DefaultUniList u) (map f)
tagToHS (TagArray t) = case tagToHS t of
  ToHS u f -> ToHS (DefaultUniArray u) (Vector.fromList . map f)
tagToHS TagBLS12_381_G1_Element = ToHS DefaultUniBLS12_381_G1_Element id
tagToHS TagBLS12_381_G2_Element = ToHS DefaultUniBLS12_381_G2_Element id
tagToHS TagBLS12_381_MlResult = ToHS DefaultUniBLS12_381_MlResult id

-- | The Agda type corresponding to the Plutus Core type @a@, and the conversion to it.
data FromHS a where
  FromHS :: Tag (Esc b) -> (a -> b) -> FromHS a

tagFromHS :: DefaultUni (Esc a) -> FromHS a
tagFromHS DefaultUniInteger = FromHS TagInteger id
tagFromHS DefaultUniByteString = FromHS TagByteString fromHS
tagFromHS DefaultUniString = FromHS TagString id
tagFromHS DefaultUniBool = FromHS TagBool id
tagFromHS DefaultUniUnit = FromHS TagUnit id
tagFromHS DefaultUniData = FromHS TagData dataFromHS
tagFromHS DefaultUniValue = FromHS TagValue id
tagFromHS (DefaultUniPair u v) = case (tagFromHS u, tagFromHS v) of
  (FromHS s f, FromHS t g) -> FromHS (TagPair s t) (bimap f g)
tagFromHS (DefaultUniList u) = case tagFromHS u of
  FromHS t f -> FromHS (TagList t) (map f)
tagFromHS (DefaultUniArray u) = case tagFromHS u of
  FromHS t f -> FromHS (TagArray t) (map f . Vector.toList)
tagFromHS DefaultUniBLS12_381_G1_Element = FromHS TagBLS12_381_G1_Element id
tagFromHS DefaultUniBLS12_381_G2_Element = FromHS TagBLS12_381_G2_Element id
tagFromHS DefaultUniBLS12_381_MlResult = FromHS TagBLS12_381_MlResult id
tagFromHS (DefaultUniApply _ _) = error "Application of an unknown type is not supported."
