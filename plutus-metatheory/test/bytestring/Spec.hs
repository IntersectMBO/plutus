{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TypeOperators #-}

{-| Differential property tests of the Agda implementations of the bytestring
and bitwise builtins against the Haskell implementations of the same builtins.
Also tests the conversion of constants between Haskell and Agda, and the Agda
equality on @DATA@.

The functions under test are the MAlonzo-compiled definitions exported from
@Builtin.ByteString@ under stable names via @COMPILE GHC@ pragmas. These are the
functions that the Agda CEK machines execute, and they include the bounds on the
arguments. The reference is the result of applying the builtin to the same
arguments in the Haskell CEK machine. -}
module Main (main) where

import Data.ByteString qualified as BS
import Data.Word (Word8)
import FFI.ByteString (Byte (..), ByteString (..), fromHS, toHS)
import FFI.Constant (constantFromHS, constantToHS, dataFromHS, dataToHS)
import MAlonzo.Code.Builtin.ByteString
import MAlonzo.Code.Utils (agdaEqDATA)
import PlutusCore.Builtin (HasTermLevel, ReadKnown)
import PlutusCore.Data (Data)
import PlutusCore.Default (DefaultFun (..), DefaultUni, Some, ValueOf)
import PlutusCore.Evaluation.Machine.ExBudgetingDefaults (defaultCekParametersForTesting)
import PlutusCore.Generators.QuickCheck.Builtin ()
import PlutusCore.MkPlc (builtin, mkConstant, mkIterAppNoAnn)
import PlutusCore.Name.Unique (Name)
import UntypedPlutusCore.Core.Type (Term)
import UntypedPlutusCore.Evaluation.Machine.Cek (readKnownCek)

import Test.Tasty
import Test.Tasty.QuickCheck hiding (Some)

type UTerm = Term Name DefaultUni DefaultFun ()

-- | Evaluate a builtin applied to constants with the Haskell CEK machine.
haskell :: ReadKnown UTerm a => DefaultFun -> [UTerm] -> Maybe a
haskell fun =
  either (const Nothing) Just
    . readKnownCek defaultCekParametersForTesting
    . mkIterAppNoAnn (builtin () fun)

arg :: HasTermLevel DefaultUni a => a -> UTerm
arg = mkConstant ()

-- * Generators

-- | Short bytestrings, with many bytes that are all zeros or all ones.
newtype Bytes = Bytes BS.ByteString
  deriving stock (Show)

instance Arbitrary Bytes where
  arbitrary = do
    n <- chooseInt (0, 40)
    Bytes . BS.pack <$> vectorOf n (frequency [(2, arbitrary), (1, elements [0x00, 0xFF])])
  shrink (Bytes b) = Bytes . BS.pack <$> shrink (BS.unpack b)

-- | Small integers, large integers, and integers around the limits of @Int@.
newtype Index = Index Integer
  deriving stock (Show)

instance Arbitrary Index where
  arbitrary =
    Index
      <$> frequency
        [ (8, choose (-350, 350))
        , (1, (+) <$> elements [-(2 ^ e), 2 ^ e] <*> choose (-2, 2))
        ]
    where
      e = 63 :: Int
  shrink (Index i) = Index <$> shrink i

-- | A natural number of up to 40 bytes, or a small negative number.
newtype Number = Number Integer
  deriving stock (Show)

instance Arbitrary Number where
  arbitrary =
    Number <$> oneof [choose (-3, 300), chooseInt (0, 40) >>= \n -> choose (0, 256 ^ n)]
  shrink (Number i) = Number <$> shrink i

-- * Tests

testProp :: Testable prop => TestName -> prop -> TestTree
testProp s p = testProperty s $ withNumTests 500 p

-- | For cases without random inputs.
testCase :: TestName -> Property -> TestTree
testCase s p = testProperty s $ withNumTests 1 p

bs :: Maybe ByteString -> Maybe BS.ByteString
bs = fmap toHS

conversionTests :: TestTree
conversionTests =
  testGroup
    "conversions"
    [ testProp "toHS . fromHS" $ \(Bytes b) -> toHS (fromHS b) === b
    , testProp "least significant bit first" $ \(w :: Word8) ->
        let bit i = odd (w `div` 2 ^ (i :: Int))
         in fromHS (BS.singleton w)
              === BSCons (Byte (bit 0) (bit 1) (bit 2) (bit 3) (bit 4) (bit 5) (bit 6) (bit 7)) BSNil
    ]

builtinTests :: TestTree
builtinTests =
  testGroup
    "compiled Agda vs Haskell"
    [ testProp "appendByteString" $ \(Bytes a) (Bytes b) ->
        bs (agdaAppendByteString (fromHS a) (fromHS b))
          === haskell AppendByteString [arg a, arg b]
    , testProp "consByteString" $ \(Index i) (Bytes b) ->
        bs (agdaConsByteStringV2 i (fromHS b))
          === haskell ConsByteString [arg i, arg b]
    , testProp "sliceByteString" $ \(Index i) (Index n) (Bytes b) ->
        bs (agdaSliceByteString i n (fromHS b))
          === haskell SliceByteString [arg i, arg n, arg b]
    , testProp "lengthOfByteString" $ \(Bytes b) ->
        Just (agdaLengthOfByteString (fromHS b))
          === haskell LengthOfByteString [arg b]
    , testProp "indexByteString" $ \(Bytes b) (Index i) ->
        agdaIndexByteString (fromHS b) i
          === haskell IndexByteString [arg b, arg i]
    , comparison "equalsByteString" agdaEqualsByteString EqualsByteString
    , comparison "lessThanByteString" agdaLessThanByteString LessThanByteString
    , comparison "lessThanEqualsByteString" agdaLessThanEqualsByteString LessThanEqualsByteString
    , testProp "integerToByteString" $ \e (Index w) (Number n) ->
        bs (agdaIntegerToByteString e w n)
          === haskell IntegerToByteString [arg e, arg w, arg n]
    , testProp "integerToByteString, minimal length" $ \e (Number n) ->
        bs (agdaIntegerToByteString e 0 n)
          === haskell IntegerToByteString [arg e, arg (0 :: Integer), arg n]
    , testProp "byteStringToInteger" $ \e (Bytes b) ->
        agdaByteStringToInteger e (fromHS b)
          === haskell ByteStringToInteger [arg e, arg b]
    , logical "andByteString" agdaAndByteString AndByteString
    , logical "orByteString" agdaOrByteString OrByteString
    , logical "xorByteString" agdaXorByteString XorByteString
    , testProp "complementByteString" $ \(Bytes b) ->
        bs (agdaComplementByteString (fromHS b))
          === haskell ComplementByteString [arg b]
    , testProp "shiftByteString" $ \(Bytes b) (Index i) ->
        bs (agdaShiftByteString (fromHS b) i)
          === haskell ShiftByteString [arg b, arg i]
    , testProp "rotateByteString" $ \(Bytes b) (Index i) ->
        bs (agdaRotateByteString (fromHS b) i)
          === haskell RotateByteString [arg b, arg i]
    , testProp "countSetBits" $ \(Bytes b) ->
        agdaCountSetBits (fromHS b) === haskell CountSetBits [arg b]
    , testProp "findFirstSetBit" $ \(Bytes b) ->
        agdaFindFirstSetBit (fromHS b) === haskell FindFirstSetBit [arg b]
    , testProp "readBit" $ \(Bytes b) (Index i) ->
        agdaReadBit (fromHS b) i === haskell ReadBit [arg b, arg i]
    , testProp "writeBits" $ \(Bytes b) u ->
        -- Mostly valid indices, since one invalid index makes the builtin fail.
        let len = 8 * fromIntegral (BS.length b)
            index = frequency [(30, choose (0, max 0 (len - 1))), (1, choose (-1, len))]
         in forAll (listOf index) $ \is ->
              bs (agdaWriteBits (fromHS b) is u)
                === haskell WriteBits [arg b, arg is, arg u]
    , testProp "replicateByte" $ \(Index n) (Index w) ->
        bs (agdaReplicateByte n w)
          === haskell ReplicateByte [arg n, arg w]
    ]
  where
    comparison name agdaF fun =
      testProp name $ \(Bytes a) (Bytes b) ->
        -- Also compare bytestrings with a common prefix.
        conjoin
          [ agdaF (fromHS x) (fromHS y) === haskell fun [arg x, arg y]
          | (x, y) <- [(a, b), (a, a), (a, a <> b), (a <> b, a)]
          ]
    logical name agdaF fun =
      testProp name $ \e (Bytes a) (Bytes b) ->
        bs (agdaF e (fromHS a) (fromHS b))
          === haskell fun [arg e, arg a, arg b]

{-| The behaviour at the bounds on the length of the arguments: 65536 bytes for
most builtins, 4096 bytes for @writeBits@, and 8192 bytes for the output of
@integerToByteString@ and @replicateByte@. Unbounded builtins are tested on an
input above 65536 bytes. -}
boundTests :: TestTree
boundTests =
  testGroup
    "bounds"
    [ bounded "appendByteString, first" 65536 $ \b ->
        bs (agdaAppendByteString (fromHS b) BSNil) === haskell AppendByteString [arg b, empty]
    , bounded "appendByteString, second" 65536 $ \b ->
        bs (agdaAppendByteString BSNil (fromHS b)) === haskell AppendByteString [empty, arg b]
    , bounded "consByteString" 65536 $ \b ->
        bs (agdaConsByteStringV2 1 (fromHS b)) === haskell ConsByteString [one, arg b]
    , bounded "sliceByteString" 65536 $ \b ->
        bs (agdaSliceByteString 1 1 (fromHS b)) === haskell SliceByteString [one, one, arg b]
    , unbounded "lengthOfByteString" 65537 $ \b ->
        Just (agdaLengthOfByteString (fromHS b)) === haskell LengthOfByteString [arg b]
    , bounded "indexByteString" 65536 $ \b ->
        agdaIndexByteString (fromHS b) 1 === haskell IndexByteString [arg b, one]
    , boundedComparison "equalsByteString" agdaEqualsByteString EqualsByteString
    , boundedComparison "lessThanByteString" agdaLessThanByteString LessThanByteString
    , boundedComparison "lessThanEqualsByteString" agdaLessThanEqualsByteString LessThanEqualsByteString
    , bounded "byteStringToInteger" 65536 $ \b ->
        agdaByteStringToInteger True (fromHS b) === haskell ByteStringToInteger [arg True, arg b]
    , boundedLogical "andByteString" agdaAndByteString AndByteString
    , boundedLogical "orByteString" agdaOrByteString OrByteString
    , boundedLogical "xorByteString" agdaXorByteString XorByteString
    , bounded "complementByteString" 65536 $ \b ->
        bs (agdaComplementByteString (fromHS b)) === haskell ComplementByteString [arg b]
    , bounded "countSetBits" 65536 $ \b ->
        agdaCountSetBits (fromHS b) === haskell CountSetBits [arg b]
    , bounded "findFirstSetBit" 65536 $ \b ->
        agdaFindFirstSetBit (fromHS b) === haskell FindFirstSetBit [arg b]
    , bounded "readBit" 65536 $ \b ->
        agdaReadBit (fromHS b) 1 === haskell ReadBit [arg b, one]
    , bounded "writeBits" 4096 $ \b ->
        bs (agdaWriteBits (fromHS b) [1] False)
          === haskell WriteBits [arg b, arg [1 :: Integer], arg False]
    , -- Shifts and rotations have no bound, but must not be slow on long inputs.
      longShift "shiftByteString" agdaShiftByteString ShiftByteString
    , longShift "rotateByteString" agdaRotateByteString RotateByteString
    , testCase "integerToByteString, width" $
        conjoin
          [ bs (agdaIntegerToByteString True w 1)
              === haskell IntegerToByteString [arg True, arg w, one]
          | w <- [8192, 8193]
          ]
    , testCase "integerToByteString, value" $
        conjoin
          [ bs (agdaIntegerToByteString True 0 n)
              === haskell IntegerToByteString [arg True, arg (0 :: Integer), arg n]
          | n <- [2 ^ (65536 :: Int) - 1, 2 ^ (65536 :: Int)]
          ]
    , testCase "replicateByte" $
        conjoin
          [ bs (agdaReplicateByte n 7) === haskell ReplicateByte [arg n, arg (7 :: Integer)]
          | n <- [8192, 8193]
          ]
    ]
  where
    one = arg (1 :: Integer)
    empty = arg BS.empty

    -- Compares the results at the bound and just above it.
    bounded name n prop =
      testCase name $ conjoin [prop (long n), prop (long (n + 1))]
    unbounded name n prop = testCase name $ prop (long n)
    longShift name agdaF fun =
      testCase (name <> ", long input") $
        conjoin
          [ bs (agdaF (fromHS b) k) === haskell fun [arg b, arg k]
          | let b = long 65537
          , k <- [0, 3, -3, 262148, -262148, 2 ^ (63 :: Int) - 1, -(2 ^ (63 :: Int))]
          ]
    boundedComparison name agdaF fun =
      testGroup
        name
        [ bounded "first" 65536 $ \b ->
            agdaF (fromHS b) BSNil === haskell fun [arg b, empty]
        , bounded "second" 65536 $ \b ->
            agdaF BSNil (fromHS b) === haskell fun [empty, arg b]
        ]
    boundedLogical name agdaF fun =
      testGroup
        name
        [ bounded "first" 65536 $ \b ->
            bs (agdaF True (fromHS b) BSNil) === haskell fun [arg True, arg b, empty]
        , bounded "second" 65536 $ \b ->
            bs (agdaF True BSNil (fromHS b)) === haskell fun [arg True, empty, arg b]
        ]

    long :: Int -> BS.ByteString
    long n = BS.pack (take n (cycle [0x01 .. 0xFB]))

-- * Constants

constantTests :: TestTree
constantTests =
  testGroup
    "constants"
    [ testProp "constantToHS . constantFromHS" $ \(c :: Some (ValueOf DefaultUni)) ->
        constantToHS (constantFromHS c) === c
    , testProp "dataToHS . dataFromHS" $ \(d :: Data) ->
        dataToHS (dataFromHS d) === d
    , testProp "eqDATA, equal" $ \(d :: Data) ->
        agdaEqDATA (dataFromHS d) (dataFromHS d)
    , testProp "eqDATA, similar" $ \(d :: Data) ->
        -- Shrinking removes elements or changes a single value.
        conjoin
          [ agdaEqDATA (dataFromHS d) (dataFromHS e) === (d == e)
              .&&. agdaEqDATA (dataFromHS e) (dataFromHS d) === (e == d)
          | e <- take 30 (shrink d)
          ]
    , testProp "eqDATA, unrelated" $ \(d :: Data) e ->
        agdaEqDATA (dataFromHS d) (dataFromHS e) === (d == e)
    ]

main :: IO ()
main =
  defaultMain $
    testGroup "bytestring builtins" [conversionTests, builtinTests, boundTests, constantTests]
