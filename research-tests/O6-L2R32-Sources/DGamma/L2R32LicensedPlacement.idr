module DGamma.L2R32LicensedPlacement

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R28InternalObservations
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30LicensedBraid
import DGamma.L2R32LocatedWord
import DGamma.L2R32LicensedWord
import DGamma.L2R32OriginalSupport
import DGamma.L2R32RouteBirths
import DGamma.L2R32ScheduledEarliest
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| All physical births, including the origin, on the very same A-last
||| route. The ordinal case analysis only chooses which native proof to use.
export
0 licensedALastProductionBirths : {final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  {root : Nat} -> {comp : Component Bool (\k => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace run))) ->
  (DGamma.CP3.EarliestAvailableRootBirth Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
     (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace run)) root comp birth,
   lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} root (registry (actionBeforeState birth)) = Nothing)
licensedALastProductionBirths {final} run {root} {comp} birth =
  case licensedALastRootSite (locatedActionOrdinal birth) root comp
    (trans (sym (cong (wordSlot (locatedActionOrdinal birth)) (licensedALastReadsWord run))) (locatedWordSlot birth)) of
    Left (atZero, _) => rootAtNativeOrigin (fst fixtureDictionaries) (snd fixtureDictionaries) {first = registeredState 0}
      {next = registeredState 1} 0 registeredParent OInsertTag Refl remaining birth atZero
    Right (Left (atTen, _)) => earliestNativeTailRoot placed birth
      (replace {p = LTE 10} (sym atTen) reflexive)
    Right (Right (atEleven, _)) => earliestNativeTailRoot placed birth
      (replace {p = LTE 10} (sym atEleven) (lteSuccRight reflexive))
  where
    0 remaining : Transitions (registeredState 1) final
    remaining = MoreTransitions (registeredEdge 1) (MoreTransitions (registeredEdge 2) (MoreTransitions (registeredEdge 3)
      (MoreTransitions (registeredEdge 4) (MoreTransitions (registeredEdge 5) (MoreTransitions (registeredEdge 6)
        (MoreTransitions (controlScheduleEdge False 0) (releaseRouteTrace run)))))))
    0 distinct : Not (Elem (the Nat 1) [2])
    distinct Here impossible
    distinct (There late) = absurd late
    0 placed : EarliestOnNativeTail Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace run)) 10
    placed = earliestOnReachedReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True)
      () (registry (controlScheduleState False 1)) prefixThroughSiblingRetirements [2]
      licensedALeaf licensedBRoster distinct Refl True Here Here run
