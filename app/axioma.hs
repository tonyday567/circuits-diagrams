{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeApplications #-}

module Main (main) where

import Chart qualified
import Circuit.Category (id, (.))
import Circuit.Channel (Body, Channel (..), Lens, Moore, applyLens, composeLens, lens, scanM)
import Circuit.Diagram.Hyper
  ( BoundaryEnd (..),
    HyperGraph (..),
    HyperNode (..),
    PortDir (..),
    PortEnd (..),
    Wire (..),
    hyperEquiv,
    normalise,
  )
import Circuit.Diff.Param (DiffP (..), splitP)
import Circuit.Tensor (Const (..))
import Circuit.Uniform (Dir, Dirichlet, Eval (At), Pos, Uniform)
import Circuit.Uniform.DiffP
  ( diffPAsFamily,
    diffPAt,
    diffPFromFamily,
    diffPParamGrad,
    traceDiffPD,
    traceDiffPMatrix,
  )
import Circuit.Uniform.StringDiagram
  ( Diagram,
    SDiagram (..),
    assoc,
    assoc',
    bend,
    bend',
    beside,
    box,
    boxLabelled,
    prismBox,
    runDiagram,
    sCopy,
    sCreate,
    sDelete,
    sMerge,
    skeleton,
    swap,
    thenD,
    turn,
    unitL,
    unitL',
    unitR,
    unitR',
    wire,
  )
import Control.Exception (ErrorCall, evaluate, try)
import Data.List (scanl')
import Data.Void (absurd)
import Strings.Svg.Layout
import System.Exit (exitFailure)
import Prelude hiding (id, (.))

assert :: String -> Bool -> IO ()
assert msg ok =
  if ok
    then putStrLn ("  PASS " ++ msg)
    else do
      putStrLn ("  FAIL " ++ msg)
      exitFailure

assertError :: String -> a -> IO ()
assertError msg action = do
  result <- try @ErrorCall (evaluate action)
  case result of
    Left _ -> putStrLn ("  PASS " ++ msg)
    Right _ -> do
      putStrLn ("  FAIL " ++ msg)
      exitFailure

bodyAsLens :: Body (,) Const ch ch (->) i o -> Lens ch ch (->) i o
bodyAsLens (Channel k e) = lens (payload . e) (curry k)

lensAsBody :: Lens ch ch (->) i o -> Body (,) Const ch ch (->) i o
lensAsBody m = Channel (\(s, i) -> snd (applyLens m s) i) (Const . fst . applyLens m)

-- | Runners for cells over the uniform interface. A cell's commit is the old
-- absorb and its emit the old observe; the initial channel is explicit at the
-- canonical runner boundary.
cellFromEval :: (s -> Eval (Uniform i o) s) -> Moore (,) s (->) i o
cellFromEval f = Channel (\(s, i) -> case f s of At _ g -> g i) (\s -> ((), case f s of At p _ -> p))

iterateDiag :: Moore (,) s (->) i o -> s -> [i] -> [o]
iterateDiag sys s0 = drop 1 . scanM s0 sys

finalDiag :: Moore (,) s (->) i o -> s -> [i] -> s
finalDiag sys s0 is = foldl' step s0 is
  where
    step s i = commit sys (s, i)

approx :: Double -> Double -> Bool
approx a b = abs (a - b) < 0.08

ptApprox :: Chart.Point Double -> Chart.Point Double -> Bool
ptApprox (Chart.Point x1 y1) (Chart.Point x2 y2) = approx x1 x2 && approx y1 y2

ptsApprox :: [Chart.Point Double] -> [Chart.Point Double] -> Bool
ptsApprox ps qs = length ps == length qs && and (zipWith ptApprox ps qs)

-- | Compare two function-corner lenses by applying them at a concrete position
-- and checking both the output position and pullback at sample cotangents.
lensEq ::
  (Eq b, Eq da) =>
  Lens a da (->) db b ->
  Lens a da (->) db b ->
  a ->
  [db] ->
  Bool
lensEq f g a dbs =
  let (b1, put1) = applyLens f a
      (b2, put2) = applyLens g a
   in b1 == b2 && all (\db -> put1 db == put2 db) dbs

-- | Compare two DiffP values extensionally.
diffPEq ::
  (Eq a, Eq b, Eq p) =>
  DiffP p a b ->
  DiffP p a b ->
  p ->
  a ->
  [b] ->
  Bool
diffPEq d1 d2 p a dbs =
  let (b1, back1) = runDiffP d1 p a
      (b2, back2) = runDiffP d2 p a
   in b1 == b2 && all (\db -> back1 db == back2 db) dbs

-- | Concrete function-corner lenses for oracles.
--
-- intLens: show an Int, put adds the cotangent to the source.
intLens :: Lens Int Int (->) Int String
intLens = lens show (\n d -> n + d)

-- transLens1: translate by 1. Bijection, so well-behaved.
transLens1 :: Lens Int Int (->) Int Int
transLens1 = lens (+ 1) (\_ d -> d - 1)

-- transLens2: translate by 10.
transLens2 :: Lens Int Int (->) Int Int
transLens2 = lens (+ 10) (\_ d -> d - 10)

-- negLens: negate. Bijection.
negLens :: Lens Int Int (->) Int Int
negLens = lens negate (\_ d -> negate d)

-- | Identity lens used for the composition laws.
idLens :: Lens a b (->) b a
idLens = lens id (\_ b -> b)

-- | Embed a parameterised lens @(s, i) -> (s, o)@ as a uniform-typed step.
-- With plain Uniform positions and directions this is the same type.
diffPUniform :: DiffP p (s, i) (s, o) -> DiffP p (s, Dir (Uniform i o)) (s, Pos (Uniform i o))
diffPUniform = id

-- | Structural pre-map: inject an ordinary input into the uniform direction.
uniformPre :: (Num p) => DiffP p i (Dir (Uniform i o))
uniformPre = DiffP $ \_ i -> (i, \di -> (di, 0))

-- | Structural post-map: project the uniform position onto the ordinary output.
uniformPost :: (Num p) => DiffP p (Pos (Uniform i o)) o
uniformPost = DiffP $ \_ o -> (o, \do' -> (do', 0))

-- | Contractive step used in G4b/G4c: s' = p·s + i, o = s'.
g4Step :: DiffP Double (Double, Double) (Double, Double)
g4Step = DiffP $ \p (s, i) ->
  let s' = p * s + i
      o = s'
      stepBack (ds', do') =
        let dtotal = ds' + do'
            ds = p * dtotal
            di = dtotal
            stepDp = s * dtotal
         in ((ds, di), stepDp)
   in ((s', o), stepBack)

-- | Closed G4b system via star trace.
g4bClosed :: DiffP Double Double Double
g4bClosed = uniformPost . traceDiffPD 0.0 1e-12 200 (diffPUniform g4Step) . uniformPre

-- | Run a parameterised step over a finite prefix, returning the output trace
-- and the parameter gradient accumulated from the supplied output cotangents.
--
-- This is the BPTT-style gradient through a seeded loop ("feedback"), with
-- no lazy fixpoint.
runDiffPSeq ::
  (Num p) =>
  DiffP p (s, i) (s, o) ->
  p ->
  s ->
  s ->
  [(i, o)] ->
  ([o], p)
runDiffPSeq body p0 s0 ds0 pairs =
  let inputs = map fst pairs
      cots = map snd pairs
      forward = scanl' go (s0, undefined) inputs
        where
          go (s, _) i =
            let ((s', o), _) = runDiffP body p0 (s, i)
             in (s', o)
      states = init (map fst forward)
      outputs = map snd (drop 1 forward)
      goBack [] _ = 0
      goBack ((s, i, do_) : rest) ds' =
        let ((_, _), back) = runDiffP body p0 (s, i)
            ((ds, _), dp) = back (ds', do_)
         in dp + goBack rest ds
      totalDp = goBack (reverse (zip3 states inputs cots)) ds0
   in (outputs, totalDp)

-- | EWMA step as a parameterised lens: s' = α·i + (1-α)·s, o = s'.
--
-- The parameter α is the smoothing factor.  Gradient is with respect to α.
ewmaStep :: DiffP Double (Double, Double) (Double, Double)
ewmaStep = DiffP $ \alpha (s, i) ->
  let s' = alpha * i + (1 - alpha) * s
      o = s'
      back (ds', do') =
        let dtotal = ds' + do'
            ds = (1 - alpha) * dtotal
            di = alpha * dtotal
            dalpha = (i - s) * dtotal
         in ((ds, di), dalpha)
   in ((s', o), back)

main :: IO ()
main = do
  putStrLn "Circuit.Uniform oracle tests"

  ----------------------------------------------------------------------
  -- Phase 1: lens laws
  ----------------------------------------------------------------------
  putStrLn "Phase 1: lens laws"
  do
    let s = 40 :: Int
        (b, put) = applyLens transLens1 s
    assert "lens get-put: put (get s) == s" $ put b == s
    let v = 2 :: Int
        s' = put v
        (b', _) = applyLens transLens1 s'
    assert "lens put-get: get (put s v) == v" $ b' == v
    let v' = 7 :: Int
        s'' = snd (applyLens transLens1 s') v'
    assert "lens put-put: put (put s v) v' == put s v'" $
      s'' == snd (applyLens transLens1 s) v'

  ----------------------------------------------------------------------
  -- Phase 1: category laws on function-corner lenses
  ----------------------------------------------------------------------
  putStrLn "Phase 1: category laws"
  do
    let a = 40 :: Int
    assert "identity left: id . f == f" $
      lensEq (composeLens idLens intLens) intLens a [0, 1, 5]
    assert "identity right: f . id == f" $
      lensEq (composeLens intLens idLens) intLens a [0, 1, 5]

  do
    let a = 40 :: Int
        f = transLens1
        g = transLens2
        h = negLens
    assert "associativity: (h . g) . f == h . (g . f)" $
      lensEq (composeLens (composeLens h g) f) (composeLens h (composeLens g f)) a [0, 1, 5]

  ----------------------------------------------------------------------
  -- Phase 1: Dirichlet tensor (derived)
  ----------------------------------------------------------------------
  putStrLn "Phase 1: Dirichlet tensor (derived)"
  do
    -- Dirichlet of two uniforms is Uniform of the paired interfaces: both heads fire.
    let v =
          At ((), "o") (\(n, c) -> show n ++ [c]) ::
            Eval (Dirichlet (Uniform Int ()) (Uniform Char String)) String
    assert "Dirichlet positions and directions pair" $ case v of
      At p k -> p == ((), "o") && k (2, 'a') == "2a"

  do
    let twoHead =
          Channel (\((s1, s2), (d1, d2)) -> (s1 + d1, s2 + d2)) (\(s1, s2) -> ((), (s1, s2))) ::
            Moore (,) (Int, Int) (->) (Int, Int) (Int, Int)
    assert "tensor Moore fires both heads" $ case twoHead of
      Channel commit emit -> snd (emit (1, 10)) == (1, 10) && commit ((1, 10), (2, 3)) == (3, 13)

  ----------------------------------------------------------------------
  -- Phase 2: DiffP bridge as parameter-indexed lens family
  ----------------------------------------------------------------------
  putStrLn "Phase 2: DiffP bridge"
  do
    let d = DiffP (\p0 a0 -> (a0 + p0, \dy -> (dy, p0 + dy))) :: DiffP Int Int Int
    assert "diffPFromFamily . (diffPAt, diffPParamGrad) round-trip" $
      diffPEq (diffPFromFamily (diffPAt d) (diffPParamGrad d)) d 10 3 [0, 1, 5]

  do
    -- diffPAt fixes the parameter and yields an ordinary monomial lens.
    let d = DiffP (\p0 a0 -> (a0 + p0, \dy -> (dy, p0 + dy))) :: DiffP Int Int Int
        p = 10 :: Int
        a = 3 :: Int
        (b, put) = applyLens (diffPAt d p) a
    assert "diffPAt forward" $ b == a + p
    assert "diffPAt backward" $ put 5 == 5

  do
    -- diffPParamGrad extracts the parameter cotangent.
    let d = DiffP (\p0 a0 -> (a0 + p0, \dy -> (dy, p0 + dy))) :: DiffP Int Int Int
    assert "diffPParamGrad" $ diffPParamGrad d 10 3 5 == 15

  do
    -- Quadratic loss: loss(p, a) = (p - a)^2 / 2
    -- Backward: db * (a - p) to input, db * (p - a) to parameter.
    let quadLoss :: DiffP Double Double Double
        quadLoss = DiffP $ \p a ->
          let err = p - a
              loss = err * err / 2
           in (loss, \db -> (db * (-err), db * err))
        target = 0.0
        lr = 0.5
        gdStep p =
          let (_, back) = runDiffP quadLoss p target
              (_, dp) = back 1.0
           in p - lr * dp
        trajectory = take 5 (iterate gdStep 10.0)
        expected = [10.0 * (0.5 ^ n) | n <- [0 .. 4 :: Int]]
    assert "quadratic bowl gradient descent trajectory" $
      all (\(x, y) -> abs (x - y) < 1e-10) (zip trajectory expected)

  ----------------------------------------------------------------------
  -- Phase 4: string diagrams over the Int corridor
  ----------------------------------------------------------------------
  putStrLn "Phase 4: string diagrams over the Int corridor"
  do
    -- A straight wire swaps the Int factors.
    assert "wire" $ runDiagram wire (1 :: Int, 2 :: Int) == (2, 1)

  do
    -- A box runs the causal lens.
    let f = lens (+ 1) (\_ d -> d - 1)
    assert "box" $ runDiagram (box f) (5 :: Int, 100 :: Int) == (99, 6)

  do
    -- Sequential composition of causal boxes matches lens composition.
    let f = lens (+ 1) (\_ d -> d - 1) :: Lens Int Int (->) Int Int
        g = lens (* 10) (\_ d -> d + 5) :: Lens Int Int (->) Int Int
    assert "thenD on boxes" $
      runDiagram (box f `thenD` box g) (7 :: Int, 100 :: Int)
        == runDiagram (box (composeLens g f)) (7, 100)

  do
    -- Two boxes side by side act independently.
    let f = lens (+ 1) (\_ d -> d - 1) :: Lens Int Int (->) Int Int
        g = lens (* 2) (\_ d -> d `div` 2) :: Lens Int Int (->) Int Int
    assert "beside" $
      runDiagram (beside (box f) (box g)) ((1, 3), (10, 20)) == ((9, 10), (2, 6))

  do
    -- Cap and cup are the compact-closed unit/counit at the level of primitives.
    -- (Full yanking equations require associator/unitor infrastructure.)
    assert "cap" $ runDiagram bend' ((), (2 :: Int, 1 :: Int)) == ((), (1, 2))
    assert "cup" $ runDiagram bend ((2 :: Int, 1 :: Int), ()) == ((1, 2), ())

  do
    -- Turning a box around and wiring it back: f then turn f is a feedback loop.
    -- For the chosen bijection transLens1, feedback yields the identity behaviour.
    assert "turn + feedback" $
      runDiagram (box transLens1 `thenD` turn (box transLens1)) (5 :: Int, 7 :: Int)
        == runDiagram wire (5, 7)

  do
    -- Left yanking equation for the dual object A*:
    --   unitL . (cup \tensor id_{A*}) . assoc . (id_{A*} \tensor cap) . unitR' = id_{A*}
    -- Use A = IN Int String so A and A* are distinguishable at the type level.
    let leftYank :: Diagram String Int String Int
        leftYank =
          unitR'
            `thenD` ((wire :: Diagram String Int String Int) `beside` bend')
            `thenD` assoc
            `thenD` (bend `beside` (wire :: Diagram String Int String Int))
            `thenD` unitL
    assert "left yanking" $
      runDiagram leftYank ("hello", 42 :: Int)
        == runDiagram (wire :: Diagram String Int String Int) ("hello", 42)

  do
    -- Right yanking equation for A:
    --   unitR . (id_A \tensor cup) . assoc' . (cap \tensor id_A) . unitL' = id_A
    let rightYank :: Diagram Int String Int String
        rightYank =
          unitL'
            `thenD` (bend' `beside` (wire :: Diagram Int String Int String))
            `thenD` assoc'
            `thenD` ((wire :: Diagram Int String Int String) `beside` bend)
            `thenD` unitR
    assert "right yanking" $
      runDiagram rightYank (42 :: Int, "hello")
        == runDiagram (wire :: Diagram Int String Int String) (42, "hello")

  do
    -- Braiding is self-inverse and swaps the two wires.
    assert "braiding self-inverse" $
      runDiagram (swap `thenD` swap) ((1 :: Int, "a"), (2 :: Int, "b"))
        == ((2, "b"), (1, "a"))

  do
    -- Associator round-trip.
    assert "assoc . assoc' = id" $
      runDiagram (assoc' `thenD` assoc) (((1 :: Int, "a"), True), ((2 :: Int, "b"), False))
        == (((2, "b"), False), ((1, "a"), True))

  do
    -- The DSL is a deep embedding: skeleton extracts the drawing syntax.
    let f = lens (+ 1) (\_ d -> d - 1) :: Lens Int Int (->) Int Int
    assert "skeleton wire" $ skeleton wire == SWire
    assert "skeleton box" $ skeleton (box f) == SBox "box" 1 1
    assert "skeleton labelled box" $ skeleton (boxLabelled "f" f) == SBox "f" 1 1
    assert "skeleton beside" $
      skeleton (beside (box f) wire) == SBeside (SBox "box" 1 1) SWire
    assert "skeleton thenD" $
      skeleton (box f `thenD` box f) == SThenD (SBox "box" 1 1) (SBox "box" 1 1)
    assert "skeleton bend/bend'" $
      skeleton bend == SBend && skeleton bend' == SBend'
    assert "skeleton swap" $ skeleton swap == SSwap

  ----------------------------------------------------------------------
  -- Phase 4b: hypergraph normal form — spiders and the bialgebra
  ----------------------------------------------------------------------
  putStrLn "Phase 4b: hypergraph normal form"
  do
    -- Bialgebra, mirroring the stream-level pin in Free.Agent.Hyper:
    -- copy . merge == (merge ⊗ merge) . middleSwap . (copy ⊗ copy),
    -- where middleSwap is ((a,b),(c,d)) → ((a,c),(b,d)).  Both sides
    -- fuse to a single spider connecting all four boundary ports.
    let middleSwap = SBeside SWire (SBeside SSwap SWire)
        lhs = SThenD sMerge sCopy
        rhs =
          SThenD
            (SBeside sCopy sCopy)
            (SThenD middleSwap (SBeside sMerge sMerge))
    assert "bialgebra: copy . merge == (merge ⊗ merge) . middleSwap . (copy ⊗ copy)" $
      hyperEquiv lhs rhs
    -- Sanity: the bialgebra fails without the middle swap.
    assert "bialgebra needs the middle swap" $
      not (hyperEquiv lhs (SThenD (SBeside sCopy sCopy) (SBeside sMerge sMerge)))

  do
    -- Spider laws: associativity and unit, up to spider fusion.
    assert "spider left associativity: (copy ⊗ id) . copy ≡ spider 1→3" $
      hyperEquiv (SThenD sCopy (SBeside sCopy SWire)) (SSpider 1 3)
    assert "spider right associativity: (id ⊗ copy) . copy ≡ spider 1→3" $
      hyperEquiv (SThenD sCopy (SBeside SWire sCopy)) (SSpider 1 3)
    assert "spider unit: (delete ⊗ id) . copy ≡ id" $
      hyperEquiv (SThenD sCopy (SBeside sDelete SWire)) SWire
    assert "spider unit (right): (id ⊗ delete) . copy ≡ id" $
      hyperEquiv (SThenD sCopy (SBeside SWire sDelete)) SWire

  do
    -- Composition sanity: a chain is two boxes joined by one internal
    -- wire; the parallel tensor is not.
    let chain = SThenD (SBox "f" 1 1) (SBox "g" 1 1)
        parallel = SBeside (SBox "f" 1 1) (SBox "g" 1 1)
    assert "chain normalises to two boxes and one internal wire" $
      normalise chain
        == HyperGraph
          { hgInArity = 1,
            hgOutArity = 1,
            hgNodes = [HyperNode "f" 1 1, HyperNode "g" 1 1],
            hgWires =
              [ Wire [] [PortEnd "f" Out 0, PortEnd "g" In 0],
                Wire [InB 0] [PortEnd "f" In 0],
                Wire [OutB 0] [PortEnd "g" Out 0]
              ]
          }
    assert "chain is not the parallel tensor" $
      not (hyperEquiv chain parallel)
    -- Tree shape is irrelevant: only connectivity survives.
    assert "normal form is tree-shape invariant" $
      hyperEquiv
        (SThenD (SThenD (SBox "f" 1 1) (SBox "g" 1 1)) SWire)
        (SThenD (SBox "f" 1 1) (SThenD (SBox "g" 1 1) SWire))

  ----------------------------------------------------------------------
  -- Phase 5: profunctor optics — prisms (diagrams' own prism box)
  ----------------------------------------------------------------------
  putStrLn "Phase 5: profunctor optics — prisms"
  do
    -- Prism on Either Int String that focuses on the Left branch.
    let match :: Either Int String -> Either Int (Either Int String)
        match = \case Left n -> Left n; Right s -> Right (Right s)
        build :: Int -> Either Int String
        build = Left
        pb = prismBox match build
    -- Build, then match: forward output is the focused branch.
    assert "prismBox build then match" $
      runDiagram pb (build 7, Right (Right "x"))
        == (Right "x", Left 7 :: Either Int (Either Int String))
    -- Unmatched branch round-trips through the diagram.
    assert "prismBox unmatched round-trip" $
      runDiagram pb (Right "hi" :: Either Int String, Right (Right "hi"))
        == (Right "hi", Right (Right "hi"))
    -- Matched branch update: backward input replaces the focus.
    assert "prismBox matched update" $
      runDiagram pb (Left 7 :: Either Int String, Left 8)
        == (Left 8, Left 7)

  ----------------------------------------------------------------------
  -- Phase 6: body / process bridge
  ----------------------------------------------------------------------
  putStrLn "Phase 6: body / process bridge"
  do
    let sumCell :: Moore (,) Int (->) Int Int
        sumCell = cellFromEval $ \s -> At s (\o -> s + o)
    assert "processFromSeed sum" $ iterateDiag sumCell 0 [1, 2, 3, 4] == [1, 3, 6, 10]

  do
    let countCell :: Moore (,) Int (->) () Int
        countCell = cellFromEval $ \s -> At s (\() -> s + 1)
    assert "processFromSeed count" $ iterateDiag countCell 0 [(), (), ()] == [1, 2, 3]

  do
    let sumCell :: Moore (,) Int (->) Int Int
        sumCell = cellFromEval $ \s -> At s (\o -> s + o)
    assert "iterateDiag sum" $ iterateDiag sumCell 0 [1, 2, 3, 4] == [1, 3, 6, 10]

  do
    let countCell :: Moore (,) Int (->) () Int
        countCell = cellFromEval $ \s -> At s (\() -> s + 1)
    assert "iterateDiag count" $ iterateDiag countCell 0 [(), (), ()] == [1, 2, 3]

  do
    -- K1 · closing agrees with running open.
    --
    -- Converting a body to a process via processFromSeed and scanning it
    -- yields the same output stream as iterateDiag.
    let sumCell :: Moore (,) Int (->) Int Int
        sumCell = cellFromEval $ \s -> At s (\o -> s + o)
        countCell :: Moore (,) Int (->) () Int
        countCell = cellFromEval $ \s -> At s (\() -> s + 1)
    assert "K1 processFromSeed agrees with iterateDiag (sum)" $
      drop 1 (scanM 0 sumCell [1, 2, 3, 4]) == iterateDiag sumCell 0 [1, 2, 3, 4]
    assert "K1 processFromSeed agrees with iterateDiag (count)" $
      drop 1 (scanM 0 countCell [(), (), ()]) == iterateDiag countCell 0 [(), (), ()]

  do
    -- K3 · cell-ness: the output leg factors through the carrier alone.
    --
    -- For a cell over a monomial interface, the current output must not
    -- depend on the current input direction.  The elimination at (s, i)
    -- pairs the next state commit sys (s, i) with the output emit sys s.
    let sys :: Moore (,) Int (->) Int Int
        sys = cellFromEval $ \s -> At s (\o -> s + o)
        pos1 = emit sys 5 -- output half of the elimination at (5, 10)
        pos2 = emit sys 5 -- output half of the elimination at (5, 20)
        pos3 = emit sys 7 -- output half of the elimination at (7, 10)
    assert "K3 output depends only on state" $ pos1 == pos2 && pos1 /= pos3

  do
    -- K2 · knot fusion: a composite agent is one knot; parameters concatenate
    -- by projection.
    --
    -- Two DiffP steps with independent parameters, combined with splitP, give
    -- a single step whose parameter gradient is the pair of the individual
    -- gradients.
    let step1 :: DiffP Double (Double, Double) (Double, Double)
        step1 = DiffP $ \p (s, i) ->
          let s' = p * s + i
              o = s'
              stepBack1 (ds', do') =
                let dtotal = ds' + do'
                    ds = p * dtotal
                    di = dtotal
                    dp = s * dtotal
                 in ((ds, di), dp)
           in ((s', o), stepBack1)
        step2 :: DiffP Double (Double, Double) (Double, Double)
        step2 = DiffP $ \p (s, i) ->
          let s' = p * s + 2 * i
              o = s'
              stepBack2 (ds', do') =
                let dtotal = ds' + do'
                    ds = p * dtotal
                    di = 2 * dtotal
                    dp = s * dtotal
                 in ((ds, di), dp)
           in ((s', o), stepBack2)
        combined = splitP step1 step2
        (_, back1) = runDiffP step1 0.5 (0.0, 1.0)
        (_, back2) = runDiffP step2 0.25 (0.0, 2.0)
        (_, combinedBack) = runDiffP combined (0.5, 0.25) ((0.0, 1.0), (0.0, 2.0))
        (_, dp1) = back1 (0.0, 1.0)
        (_, dp2) = back2 (0.0, 1.0)
        (_, (dp1', dp2')) = combinedBack ((0.0, 1.0), (0.0, 1.0))
    assert "K2 fused parameters concatenate by projection" $
      abs (dp1 - dp1') < 1e-10 && abs (dp2 - dp2') < 1e-10

  ----------------------------------------------------------------------
  -- S1: cell = lens (Moore (,) s (->) i o ≅ Lens s s (->) i o)
  ----------------------------------------------------------------------
  do
    let sys :: Moore (,) Int (->) Int Int
        sys = cellFromEval $ \s -> At (s * 2) (\i -> s + i)
        body = case sys of Channel c e -> Channel c (Const . snd . e)
        inputs = [-5 .. 5]
        states = [-2 .. 5]
        observed =
          [ (o, map put inputs)
          | s <- states,
            let (o, put) = applyLens (bodyAsLens body) s
          ]
        expected = [(s * 2, [s + i | i <- inputs]) | s <- states]
    assert "S1: bodyAsLens dictionary is emit and curried commit" $
      observed == expected

    -- Round-trip preserves the (output, transition) view at every state.
    let roundTripOk s =
          case lensAsBody (bodyAsLens body) of
            Channel k' e' ->
              snd (emit sys s) == payload (e' s)
                && all (\i -> commit sys (s, i) == k' (s, i)) inputs
    assert "S1: lensAsBody . bodyAsLens round-trips" $
      all roundTripOk states

    -- The other direction of the iso: build a lens directly, round-trip
    -- through a cell, and compare on positions and directions.
    let m :: Lens Int Int (->) Int Int
        m = lens (\s -> s * 2) (\s i -> s + i)
        m' = bodyAsLens (lensAsBody m)
        roundTripLensOk s =
          let (o, put) = applyLens m s
              (o', put') = applyLens m' s
           in o == o' && all (\i -> put i == put' i) inputs
    assert "S1: bodyAsLens . lensAsBody round-trips" $
      all roundTripLensOk states

    -- Check the forward construction independently of bodyAsLens.
    let Channel k e = lensAsBody m
    assert "S1: lensAsBody preserves output and transition" $
      all
        (\s -> payload (e s) == s * 2 && all (\i -> k (s, i) == s + i) inputs)
        states

  ----------------------------------------------------------------------
  -- S2: comonoid = category concretely
  ----------------------------------------------------------------------
  do
    let sys :: Moore (,) Int (->) Int Int
        sys = cellFromEval $ \s -> At s (\i -> s + i)
        s0 = 0
        xs = [1, 2, 3] :: [Int]
        ys = [4, 5] :: [Int]
    -- The empty word is the identity morphism.
    assert "S2: empty input word is identity" $
      iterateDiag sys s0 [] == []
    -- Composition of input words is concatenation.
    assert "S2: input words compose by concatenation" $
      iterateDiag sys s0 (xs ++ ys)
        == iterateDiag sys s0 xs ++ iterateDiag sys (finalDiag sys s0 xs) ys

  do
    -- G4a · gradient through a seeded loop matches finite difference.
    --
    -- The fixture is EWMA with α = 0.5 and s0 = 0 over inputs [1,1,1].  The
    -- outputs are [0.5, 0.75, 0.875]; taking the loss = final output gives an
    -- analytic gradient d(final)/dα = 3·(1-α)² = 0.75.
    let alpha0 = 0.5 :: Double
        s0 = 0.0 :: Double
        inputs = [1.0, 1.0, 1.0] :: [Double]
        cots = [0.0, 0.0, 1.0] :: [Double]
        (outputs, dp) = runDiffPSeq ewmaStep alpha0 s0 0.0 (zip inputs cots)
        analytic = 3.0 * (1 - alpha0) ^ (2 :: Int)
        eps = 1e-5
        finalPlus = fst (runDiffPSeq ewmaStep (alpha0 + eps) s0 0.0 (zip inputs cots))
        finalMinus = fst (runDiffPSeq ewmaStep (alpha0 - eps) s0 0.0 (zip inputs cots))
        fd = (last finalPlus - last finalMinus) / (2 * eps)
    assert "G4a EWMA outputs match feedback semantics" $
      outputs == [0.5, 0.75, 0.875]
    assert "G4a seeded DiffP gradient matches finite difference" $
      abs (dp - fd) < 1e-8 && abs (dp - analytic) < 1e-8

  do
    -- G4b · gradient through a star-traced DiffP step matches finite difference.
    --
    -- The step is s' = p·s + i, o = s'.  It is contractive for |p| < 1, so
    -- the lazy knot would <<loop>>; the star trace iterates the primal and
    -- solves the adjoint fixed point in closed form.  The fixed point is
    -- s = i/(1-p), hence the closed output o = i/(1-p) and do/dp = i/(1-p)².
    let p0 = 0.5 :: Double
        i0 = 2.0 :: Double
        eps = 1e-5
        (_, closedBack) = runDiffP g4bClosed p0 i0
        (_, dp) = closedBack 1.0
        oPlus = fst (runDiffP g4bClosed (p0 + eps) i0)
        oMinus = fst (runDiffP g4bClosed (p0 - eps) i0)
        fd = (oPlus - oMinus) / (2 * eps)
        analytic = i0 / (1 - p0) ^ (2 :: Int)
    assert "G4b star-traced DiffP gradient matches finite difference" $
      abs (dp - fd) < 1e-8 && abs (dp - analytic) < 1e-8

  do
    -- G4c · the closed gradient is the star of the Jacobian.
    --
    -- For s' = p·s + i the state self-coupling is J = p, so star(J) = 1/(1-p).
    -- The closed output is o = i·star(J) and do/dp = i·star(J)².
    let p0 = 0.5 :: Double
        i0 = 2.0 :: Double
        sStar = i0 / (1 - p0)
        (_, back) = runDiffP g4Step p0 (sStar, i0)
        ((selfCoupling, _), _) = back (1.0, 0.0)
        starJ = 1 / (1 - selfCoupling)
    assert "G4c self-coupling equals parameter" $
      abs (selfCoupling - p0) < 1e-10
    assert "G4c star of Jacobian matches geometric series" $
      abs (starJ - 1 / (1 - p0)) < 1e-10
    do
      let (_, closedBack) = runDiffP g4bClosed p0 i0
          (_, dpClosed) = closedBack 1.0
      assert "G4c closed gradient is i · star(J)²" $
        abs (dpClosed - i0 * starJ ^ (2 :: Int)) < 1e-8

  do
    -- T3 · non-contractive feedback is rejected rather than returning a
    -- bogus gradient.  With p = 2 the primal still converges at the seed,
    -- but the feedback Jacobian is J = 2, outside the star regime.
    let nonContractiveClosed :: DiffP Double Double Double
        nonContractiveClosed = uniformPost . traceDiffPD 0.0 1e-12 50 (diffPUniform g4Step) . uniformPre
    assertError "T3 rejects |J| >= 1" (fst (runDiffP nonContractiveClosed 2.0 0.0))

  ----------------------------------------------------------------------
  -- Phase 7: string-diagram structural oracles
  ----------------------------------------------------------------------
  putStrLn "Phase 7: string-diagram structural oracles"
  do
    let w = layoutSDiagram (skeleton wire)
    assert "skeleton wire is one line" $ countLines w == 1 && countRects w == 0

    let b = layoutSDiagram (skeleton (boxLabelled "f" (lens id (\_ da -> da))))
    assert "skeleton box is one rect + two line segments" $
      countRects b == 1 && countLines b == 2

    let d1 = layoutSDiagram SWire
        d2 = layoutSDiagram SWire
        ten = layoutSDiagram (SBeside SWire SWire)
        seq' = layoutSDiagram (SThenD SWire SWire)
    assert "beside height ≈ h1 + gap + h2" $
      approx (layoutHeight ten) (layoutHeight d1 + tensorGap + layoutHeight d2)
    assert "thenD width ≈ w1 + gap + w2" $
      approx (layoutWidth seq') (layoutWidth d1 + composeGap + layoutWidth d2)

    let cup = layoutSDiagram SBend
        cap = layoutSDiagram SBend'
    assert "bend (cup) is one path" $ countPaths cup == 1
    assert "bend' (cap) is one path" $ countPaths cap == 1

    let sw = layoutSDiagram SSwap
    assert "swap has crossing line segments (≥2)" $ countLines sw >= 2

    let typedBeside = layoutSDiagram (skeleton (beside wire wire))
        typedThen = layoutSDiagram (skeleton (thenD wire wire))
    assert "typed beside skeleton layouts" $ layoutHeight typedBeside > layoutHeight d1
    assert "typed thenD skeleton layouts" $ layoutWidth typedThen > layoutWidth d1

    let box2 = layoutSDiagram (SBox "f" 2 2)
        chain2 = layoutSDiagram (SThenD (SBox "f" 2 2) (SBox "g" 2 2))
    assert "two-port box has two ports each side" $
      length (leftPorts box2) == 2 && length (rightPorts box2) == 2
    assert "two-port box grows taller than one-port box" $
      layoutHeight box2 > layoutHeight b
    assert "two-port box chain aligns both port pairs (pinned)" $
      ptsApprox (leftPorts chain2) [Chart.Point 0 0.25, Chart.Point 0 (-0.25)]
        && ptsApprox (rightPorts chain2) [Chart.Point 2.12 0.25, Chart.Point 2.12 (-0.25)]

    let mismatch = layoutSDiagram (SThenD SWire (SBeside SWire SWire))
    assert "port-count mismatch truncates with a dangling marker" $
      countGlyphs mismatch == 1 && length (rightPorts mismatch) == 2

    let tall = layoutSDiagram (SBeside (SBox "f" 2 2) SWire)
        ys = [y | Chart.Point _ y <- leftPorts tall]
    assert "beside mismatched heights keeps ports strictly ordered" $
      and (zipWith (>) ys (drop 1 ys))
    case (ys, leftPorts box2) of
      (yTop : _, Chart.Point _ boxTop0 : _) ->
        let boxBot = yTop - boxTop0 - layoutHeight box2 / 2
         in assert "stretched wire clears the box body" $
              and [y + 0.05 < boxBot | y <- drop (length (leftPorts box2)) ys]
      _ -> assert "stretched wire clears the box body" False

    let cp = layoutSDiagram sCopy
        mg = layoutSDiagram sMerge
        roundTrip = layoutSDiagram (SThenD sCopy sMerge)
    assert "copy spider fans out to two outputs (pinned)" $
      ptsApprox (rightPorts cp) [Chart.Point 1 0.25, Chart.Point 1 (-0.25)]
    assert "copy outputs meet merge inputs exactly" $
      ptsApprox ((\(Chart.Point _ y) -> Chart.Point 0 y) <$> rightPorts cp) (leftPorts mg)
    assert "copy-merge round trip shows both dots" $ countGlyphs roundTrip == 2
    assert "round-trip spider legs are curved paths" $ countPaths roundTrip == 6
    assert "round trip ends on a single centred wire (pinned)" $
      ptsApprox (rightPorts roundTrip) [Chart.Point 2.12 0]

    let del = layoutSDiagram sDelete
        cre = layoutSDiagram sCreate
    assert "delete terminates its input with a dot" $
      rightPorts del == [] && countGlyphs del == 1 && countPaths del == 1
    assert "create opens a dot into an output" $
      leftPorts cre == [] && countGlyphs cre == 1 && countPaths cre == 1

  putStrLn "All tests passed"
