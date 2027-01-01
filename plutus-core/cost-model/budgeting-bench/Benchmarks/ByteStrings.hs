module Benchmarks.ByteStrings (makeBenchmarks) where

import Common
import Generators

import PlutusCore

import Criterion.Main
import Data.ByteString qualified as BS
import System.Random (StdGen, randomR)

import Hedgehog qualified as H

---------------- ByteString builtins ----------------

integerLength :: BS.ByteString -> Integer
integerLength = fromIntegral . BS.length

-- Arguments for off-diagonal pairs when we expect the time to be constant.
-- Benchmark the function over an 8x8 grid with no two sizes equal.  Both
-- sets together are evenly spaced across the full range of valid CByteString
-- sizes (0 to 65536 bytes), so that no pair has equal arguments.
smallerByteStrings8x8 :: H.Seed -> H.Seed -> ([BS.ByteString], [BS.ByteString])
smallerByteStrings8x8 seed1 seed2 =
  ( makeSizedByteStrings seed1 sizes1
  , makeSizedByteStrings seed2 sizes2
  )
  where
    sizes = evenlySpacedByteStringSizes 16
    sizes1 = [s | (i, s) <- zip [0 :: Int ..] sizes, even i]
    sizes2 = [s | (i, s) <- zip [0 :: Int ..] sizes, odd i]

-- Arguments for single-argument benchmarks: 150 entries, evenly spaced across
-- the full range of valid CByteString sizes (0 to 65536 bytes).
-- Note that the length is eight times the size.
smallerByteStrings150 :: H.Seed -> [BS.ByteString]
smallerByteStrings150 seed = makeSizedByteStrings seed $ evenlySpacedByteStringSizes 150

-- Arguments for two-argument benchmarks: 21 entries, evenly spaced across the
-- full range of valid CByteString sizes (0 to 65536 bytes).
-- Note that the length is eight times the size.
largerByteStrings21 :: H.Seed -> [BS.ByteString]
largerByteStrings21 seed = makeSizedByteStrings seed $ evenlySpacedByteStringSizes 21

benchTwoByteStrings :: DefaultFun -> Benchmark
benchTwoByteStrings name =
  createTwoTermBuiltinBench name [] (largerByteStrings21 seedA) (largerByteStrings21 seedB)

benchLengthOfByteString :: Benchmark
benchLengthOfByteString =
  bgroup (show name) $ fmap mkBM (smallerByteStrings150 seedA)
  where
    mkBM b = benchDefault (showMemoryUsage b) $ mkApp1 name [] b
    name = LengthOfByteString

-- Copy the byteString here, because otherwise it'll be exactly the same and the equality will
-- short-circuit.
benchSameTwoByteStrings :: DefaultFun -> Benchmark
benchSameTwoByteStrings name =
  createTwoTermBuiltinBenchElementwise name [] $ pairWith BS.copy inputs
  where
    inputs = smallerByteStrings150 seedA

{- Here we benchmark different pairs of bytestrings elementwise.  This is used to
 get times for off-diagonal comparisons, which we expect to be roughly constant
 since the equality test returns quickly in that case.  We want the inputs to be
 of different sizes so that we can recognise the corresponding data in the R
 code; an alternative (perhaps better) would be to save the results under a
 different name (`EqualsByteString2` or something similar), but that would
 require some quite large changes.
-}
benchDifferentSizedByteStrings :: DefaultFun -> Benchmark
benchDifferentSizedByteStrings name =
  createTwoTermBuiltinBench name [] inputs1 inputs2
  where
    (inputs1, inputs2) = smallerByteStrings8x8 seedA seedB

-- This is constant, even for large inputs
benchIndexByteString :: StdGen -> Benchmark
benchIndexByteString gen =
  createTwoTermBuiltinBenchElementwise
    IndexByteString
    []
    $ zip bytestrings (randomIndices gen bytestrings)
  where
    bytestrings = makeSizedByteStrings seedA $ evenlySpacedNonEmptyByteStringSizes 150
    randomIndices gen1 l =
      case l of
        [] -> []
        b : bs ->
          let (i, gen2) = randomR (0, (integerLength b) - 1) gen1
           in i : randomIndices gen2 bs

{- This should be constant time, since the underlying operations are just
   returning modified pointers into a C array.  We still want a decent number of
   data points, so we generate ten bytestrings evenly spaced over the full
   range of valid CByteString sizes (0 to 65536 bytes) and for each of them look
   at four choices each of starting index and length of slice (so 16
   (index,length) pairs for each bytestring size). -}
benchSliceByteString :: Benchmark
benchSliceByteString =
  let name = SliceByteString
      quarters n = if n < 4 then [n] else [0, t .. (n - t)] where t = n `div` 4
      -- quarters n may contain more than four elements if n < 16, but we
      -- won't encounter that case.  For n<4 then the 'else' branch would give
      -- you an infinite list of zeros.
      byteStrings = makeSizedByteStrings seedA $ evenlySpacedByteStringSizes 10
      mkBMsFor b =
        [ bgroup
            (showMemoryUsage start)
            [ bgroup
                (showMemoryUsage len)
                [benchDefault (showMemoryUsage b) $ mkApp3 name [] start len b]
            | len <- quarters (blen - start)
            ]
        | start <- quarters blen
        ]
        where
          blen = integerLength b
   in bgroup (show name) $ concatMap mkBMsFor byteStrings

benchConsByteString :: Benchmark
benchConsByteString =
  createTwoTermBuiltinBench ConsByteString [] [n] (smallerByteStrings150 seedA)
  where
    n = 123 :: Integer

-- The precise numbers don't seem to matter here, as long as they are in
-- the range of [0..255] (Word8). Otherwise
-- we run the risk of costing also the (fast) failures of the builtin call.
-- The value 123 is also well within the CInteger bounds.

makeBenchmarks :: StdGen -> [Benchmark]
makeBenchmarks gen =
  [ benchTwoByteStrings AppendByteString
  , benchConsByteString
  , benchLengthOfByteString
  , benchIndexByteString gen
  , benchSliceByteString
  ]
    <> [benchDifferentSizedByteStrings EqualsByteString]
    <> ( benchSameTwoByteStrings
           <$> [EqualsByteString, LessThanEqualsByteString, LessThanByteString]
       )
