module Main (main) where

import Codec.Serialise (deserialiseOrFail, serialise)
import Control.DeepSeq (force)
import Control.Exception (evaluate)
import Criterion.Main (Benchmark, bench, bgroup, defaultMain, env, nf)
import Data.ByteString qualified as BS
import Data.ByteString.Lazy qualified as BSL
import Data.Word (Word8)
import PlutusCore.Data (Data (..))
import Prelude

nestedMap :: Word8 -> Word8 -> Data
nestedMap policies assets =
  Map
    [ (B (BS.singleton policy), Map [(B (BS.singleton asset), I 1) | asset <- [1 .. assets]])
    | policy <- [1 .. policies]
    ]

decode :: BSL.ByteString -> Maybe Data
decode = either (const Nothing) Just . deserialiseOrFail

decodeBench :: String -> Data -> Benchmark
decodeBench name datum = env prepare $ \ ~(valid, truncated) ->
  bgroup name [bench "success" $ nf decode valid, bench "truncated" $ nf decode truncated]
  where
    prepare = do
      let bytes = serialise datum
      inputs <- evaluate $ force (bytes, BSL.take (BSL.length bytes - 1) bytes)
      if decode (fst inputs) == Just datum && decode (snd inputs) == Nothing
        then pure inputs
        else fail "unexpected decode result for benchmark fixture"

main :: IO ()
main =
  defaultMain
    [ decodeBench "empty" (nestedMap 0 0)
    , decodeBench "one-policy" (nestedMap 1 64)
    , decodeBench "many-policies" (nestedMap 64 1)
    ]
