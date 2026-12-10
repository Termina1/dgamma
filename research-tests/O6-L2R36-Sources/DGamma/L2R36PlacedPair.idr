module DGamma.L2R36PlacedPair

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35HistoryBox
import DGamma.L2R36SiblingCells
import DGamma.L2R36ReachedCells
import DGamma.L2R36SupportOrder
import DGamma.L2R36InputCursor
import DGamma.L2R36SiblingInputs
import DGamma.L2R36HistorySplice
import DGamma.L2R36Placement
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| One pair of physical trajectories, not an equality of endpoint
||| states. The placement field uses the original AB supportState as
||| required by CanonicalSchedule; the BA order and cells are separate.
public export
record PlacedSiblingPair {0 aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String}
  (0 original : Transitions (siblingState 0) aEnd) (0 actual : Transitions (siblingState 0) bEnd) where
  constructor MkPlacedSiblingPair
  placedCursor : ExactInputCursor (fst fixtureDictionaries) original actual
  0 originalFinishedRegistry : SiblingFinishedCells aEnd
  0 actualFinishedRegistry : SiblingFinishedCells bEnd
  0 originalFinishedOrder : LinearizesSupport Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) aEnd [0,3,4,5]
  0 actualFinishedOrder : LinearizesSupport Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) bEnd [0,3,4,5]
  0 placedHistories : RoutedHistoryBox (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) original actual
  0 placedProductionInput : CanonicalInputPlacement Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) aEnd [0,3,4,5] original actual

||| Assemble from the actual boundary-owned route components without
||| exposing any root-placement, child-placement or final-history oracle.
export
0 placeSiblingAtBoundary : {0 aCut, aEnd, bCut, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  (oldRun : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [1,2] [(4, anchorComponent True), (5, anchorComponent False)] aCut) ->
  (oldLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] aCut aEnd) ->
  (newRun : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] bCut) ->
  (newLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] bCut bEnd) ->
  (0 beforeCells : SiblingFinishedCells aEnd) -> (0 afterCells : SiblingFinishedCells bEnd) ->
  (cursor : ExactInputCursor (fst fixtureDictionaries)
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace oldRun))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife))
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace newRun))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) newLife))) ->
  PlacedSiblingPair
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace oldRun))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife))
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace newRun))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) newLife))
placeSiblingAtBoundary {aEnd} {bEnd} oldRun oldLife newRun newLife beforeCells afterCells cursor =
  MkPlacedSiblingPair cursor beforeCells afterCells
    (finishedSiblingLinearizes aEnd beforeCells) (finishedSiblingLinearizes bEnd afterCells)
    (siblingBoundaryHistories oldRun oldLife newRun newLife)
    (placeExtendedBA
      (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace oldRun))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife))
      beforeCells newRun newLife cursor)

||| Closed positive instance on R34's deferred result and R35's actual
||| checked lifespines. Both trace values are carried by placedCursor;
||| the original supportState is its own AB Finish, not the BA Finish.
export
0 actualSiblingPlacement : (cut : SystemState Nat Bool (\key => Unit) Unit String **
  route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut **
  final : SystemState Nat Bool (\key => Unit) Unit String **
  life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final **
  PlacedSiblingPair
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) originalNeutralPair))
    (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))
actualSiblingPlacement = complete siblingOriginalRoute originalNeutralPair originalFinishedCells actualSiblingInputAdvance
  where
    0 complete : {0 aCut, aEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
      (oldRun : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
        [1,2] [(4, anchorComponent True), (5, anchorComponent False)] aCut) ->
      (oldLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] aCut aEnd) ->
      (0 beforeCells : SiblingFinishedCells aEnd) ->
      (extended : (cut : SystemState Nat Bool (\key => Unit) Unit String **
        route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
          (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
          [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut **
        final : SystemState Nat Bool (\key => Unit) Unit String **
        life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final **
        (ExactInputCursor (fst fixtureDictionaries)
          (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace oldRun))
            (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife))
          (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
            (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)),
         SiblingFinishedCells final))) ->
      (cut : SystemState Nat Bool (\key => Unit) Unit String **
       route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
         (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
         [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut **
       final : SystemState Nat Bool (\key => Unit) Unit String **
       life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final **
       PlacedSiblingPair
         (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace oldRun))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) oldLife))
         (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))
    complete oldRun oldLife beforeCells (cut ** route ** final ** life ** (cursor, afterCells)) =
      (cut ** route ** final ** life ** placeSiblingAtBoundary oldRun oldLife route life beforeCells afterCells cursor)
