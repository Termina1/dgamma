module DGamma.L2R24VectorExercise

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22TripleCases
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleFixture
import DGamma.L2R23MeasuredReach
import DGamma.L2R23TripleMotion
import DGamma.L2R23TripleReached
import DGamma.L2R23TwoDelay
import DGamma.L2R24MeasuredIteration
import DGamma.L2R24TripleFixture
import DGamma.Metatheory
import DGamma.L2R6Phase
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import Data.List.Elem
import Decidable.Decidable
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable old coordinate vector at a producer-owned actual trace.
public export
0 measuredRootVector : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) -> List Nat
measuredRootVector {name} {key} {world} {error} {value} ne ke trail = map distanceAt (scanRootCatalog 0 trail)
  where
    0 distanceAt : RootCatalogEntry name key world error value -> Nat
    distanceAt entry = rootDistance ne ke trail (catalogOrdinal entry)

||| A finite receipt for four observed native vectors. The producer below
||| supplies these four indices from one abstract measured path, so the
||| record does not elaborate four dependent replay telescopes at once.
public export
record FourMeasuredVectors (source, first, second, third : List Nat) where
  constructor MkFourMeasuredVectors
  0 sourceVector : source = [0,1,2]
  0 firstVector : first = [0,0,2]
  0 secondVector : second = [0,0,1]
  0 thirdVector : third = [0,0,0]
