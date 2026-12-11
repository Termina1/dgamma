module DGamma.L2R48ActualPlacement

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R36SiblingCells
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R39ParentStem
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45CallFacts
import DGamma.L2R45Survivor
import DGamma.L2R45Roots
import DGamma.L2R47Original
import DGamma.L2R48Inputs
import DGamma.L2R48Placement
import DGamma.CP5RankedEarlyApplicabilitySpike

%default total
%unbound_implicits off


||| Source-mode assembler: literal inputs from actual ready routes,
||| production timing on the returned births, and support from the
||| independently checked original cells. No input result is supplied.
export
0 placementThroughRoutedRoots : {a0, b0 : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 a3, b3, a4, b4, a5, b5 : SystemState Nat Bool (\key => Unit) Unit String} ->
  (old : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) [1,2]
    [(4, anchorComponent True), (5, anchorComponent False)] a0) ->
  (new : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) [2,1]
    [(4, anchorComponent True), (5, anchorComponent False)] b0) ->
  (0 ready : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit} (fst fixtureDictionaries) 0 (registry (siblingState 10)) [2,1]) ->
  (aChild : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] a0 a3) -> (bChild : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] b0 b3) ->
  (aFour : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] a3 a4) -> (bFour : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] b3 b4) ->
  (aFive : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] a4 a5) -> (bFive : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] b4 b5) ->
  (0 childCells : SiblingFinishedCells a3) -> (0 origFour : Root4Frame a3 a4) -> (0 origFive : Root45Cells a5) ->
  CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) a5 [0,3,4,5]
    (appendTransitions (appendTransitions (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace old)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) aChild)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) aFour)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) aFive))
    (appendTransitions (appendTransitions (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace new)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) bChild)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) bFour)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) bFive))
placementThroughRoutedRoots old new ready aChild bChild aFour bFour aFive bFive childCells origFour origFive =
  placeAcrossRoot45
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace new)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) bChild))
    (placeAtChildBoundary
      (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace old)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) aChild)) childCells new bChild
      (appendCheckedLifeInputs (fst fixtureDictionaries) (snd fixtureDictionaries) (literalAtReadyRoutes old new ready) aChild bChild))
    aFour bFour aFive bFive origFour origFive
