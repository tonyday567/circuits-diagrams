module Main where

import Circuit.Channel (Lens, applyLens, composeLens, lens, uniformLens)
import Circuit.Diff.Param (DiffP (..))
import Circuit.Syntax (Syntax (Lift), eval)
import Circuit.Trace (FreeTrace)
import Circuit.Uniform.DiffP
import Circuit.Uniform.Int
import Circuit.Uniform.StringDiagram

check :: String -> Bool -> IO Bool
check name ok = do
  putStrLn $ (if ok then "PASS " else "FAIL ") <> name
  pure ok

cz :: Lens x xd (->) yd y -> IntMorph (,) (FreeTrace (,) (->)) x xd y yd
cz m = IntMorph (Lift (\(a, db) -> let (b, put) = applyLens m a in (put db, b)))

main :: IO ()
main = do
  let l1 = uniformLens (+ 10) (* 2) :: Lens Int Int (->) Int Int
      l2 = lens show (\n delta -> n + delta) :: Lens Int Int (->) Int String
      f = uniformLens (+ 1) (* 2) :: Lens Int Int (->) Int Int
      g = uniformLens (* 10) (+ 5) :: Lens Int Int (->) Int Int
      d = (DiffP $ \p a -> (p * a, \db -> (p * db, a * db))) :: DiffP Double Double Double
      d' = diffPFromFamily (diffPAsFamily d) (diffPParamGrad d)
      (b, put) = applyLens (composeLens g f) 7
      (diffB, diffPut) = applyLens (diffPAt d 2) 3
  results <-
    sequence
      [ check "causal pair lens" $ runIntMorph (causal l1) (100, 3) == (6, 110),
        check "point-dependent causal lens" $ runIntMorph (causal l2) (40, 2) == (42, "40"),
        check "pair-lens composition" $ b == 80 && put 100 == 210,
        check "Int composition matches pair-lens composition" $
          eval (runIntMorph (comp (cz g) (cz f) :: IntMorph (,) (FreeTrace (,) (->)) Int Int Int Int)) (7, 100)
            == (210, 80),
        check "StringDiagram box executes pair lens" $
          runDiagram (box l2) (40, 2) == (42, "40"),
        check "StringDiagram label survives" $ case skeleton (boxLabelled "row" l2) of
          SBox "row" 1 1 -> True
          _ -> False,
        check "DiffP fixed-parameter lens" $ diffB == 6 && diffPut 4 == 8 && diffPParamGrad d 2 3 4 == 12,
        check "DiffP family round trip" $ case d' of
          DiffP run -> let (b0, back) = run 2 3 in b0 == 6 && back 4 == (8, 12)
      ]
  if and results then putStrLn "all green" else error "Uniform diagrams oracle failed"
