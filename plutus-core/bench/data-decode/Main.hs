{-# LANGUAGE LambdaCase #-}

module Main (main) where

import Codec.Serialise (deserialiseOrFail, serialise)
import Control.DeepSeq (force)
import Control.Exception (evaluate)
import Criterion.Main (Benchmark, bench, bgroup, defaultMain, env, nf)
import Data.Bifunctor (first)
import Data.ByteString qualified as BS
import Data.ByteString.Lazy qualified as BSL
import Data.Word (Word16)
import GHC.Stats
import PlutusCore.Builtin (BuiltinResult (..))
import PlutusCore.Data (Data (..), DataWithValues (..))
import PlutusCore.Value qualified as Value
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.Mem (performGC)
import Prelude

nestedMap :: (Enum a, Num a) => (a -> BS.ByteString) -> a -> a -> Data
nestedMap key policies assets =
  Map
    [ (B (key policy), Map [(B (key asset), I 1) | asset <- [1 .. assets]])
    | policy <- [1 .. policies]
    ]

decodeBench :: (BSL.ByteString -> Maybe Data) -> String -> Data -> Benchmark
decodeBench decode name datum = env prepare $ \ ~(valid, truncated) ->
  bgroup name [bench "success" $ nf decode valid, bench "truncated" $ nf decode truncated]
  where
    prepare = do
      let bytes = serialise datum
      inputs <- evaluate $ force (bytes, BSL.take (BSL.length bytes - 1) bytes)
      if decode (fst inputs) == Just datum && decode (snd inputs) == Nothing
        then pure inputs
        else fail "unexpected decode result for benchmark fixture"

-- Run one decode per process with +RTS -T -A16k -G1 for GC-sampled residency.
-- Read and force the input before collecting the baseline.
measureFile :: (BSL.ByteString -> Either String Data) -> FilePath -> IO ()
measureFile decode path = do
  bytes <- BSL.fromStrict <$> BS.readFile path
  _ <- evaluate (force bytes)
  performGC
  before <- getRTSStats
  start <- getCPUTime
  result <- evaluate (force (decode bytes))
  end <- getCPUTime
  performGC
  after <- getRTSStats
  putStrLn $
    unwords
      [ either id (const "success") result
      , "bytes=" ++ show (BSL.length bytes)
      , "cpu_ps=" ++ show (end - start)
      , "allocated_bytes=" ++ show (allocated_bytes after - allocated_bytes before)
      , "baseline_live_bytes=" ++ show (gcdetails_live_bytes (gc before))
      , "process_peak_live_bytes=" ++ show (max_live_bytes after)
      ]

main :: IO ()
main =
  getArgs >>= \case
    ["--decode-legacy", path] -> measureFile (first show . deserialiseOrFail) path
    ["--decode-native", path] ->
      measureFile (fmap unDataWithValues . first show . deserialiseOrFail) path
    _ -> benchmarks

benchmarks :: IO ()
benchmarks =
  defaultMain $
    [ fixtures BS.singleton name policies assets
    | (name, policies, assets) <- [("empty", 0, 0), ("one-policy", 1, 64), ("many-policies", 64, 1)]
    ]
      ++ [ bgroup
             "scaling"
             [ fixtures key16 (shape ++ "/" ++ show n) policies assets
             | n <- [64, 256, 1024, 4096]
             , (shape, policies, assets) <- [("assets", 1, n), ("policies", n, 1)]
             ]
         , fixture "mixed" mixed
         ]
  where
    key16 :: Word16 -> BS.ByteString
    key16 n = BS.pack [fromIntegral (n `div` 256), fromIntegral n]
    mixed =
      Map
        [ (B (key16 policy), Map [(B (key16 asset), I (amount policy asset)) | asset <- [1 .. count]])
        | policy <- [1 .. 64]
        , let count = 1 + policy `mod` 16
        ]
    amount policy asset
      | odd policy && odd asset = negate (2 ^ (100 :: Int))
      | otherwise = 1
    legacy = either (const Nothing) Just . deserialiseOrFail
    native = either (const Nothing) (Just . unDataWithValues) . deserialiseOrFail
    fixtures key name policies assets = fixture name (nestedMap key policies assets)
    fixture name datum =
      case Value.unValueData datum of
        BuiltinSuccess v ->
          bgroup
            name
            [ decodeBench legacy "legacy-map" datum
            , decodeBench native "map" datum
            , decodeBench native "value" (V v)
            ]
        _ -> error "invalid benchmark value"
