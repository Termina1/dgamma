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

import DGamma.CP5ConfluenceDeletionChainSpike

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

||| Root0 strictly precedes its actual Begin, Iter and Finish; the other
||| two actual roots have no earlier or later lifecycle by their own name.
export
0 licensedALastRootLifetimes : {final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  {root : Nat} -> {comp : Component Bool (\k => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace run))) ->
  {action : Action Nat Bool (\k => Unit) Unit String} ->
  (life : LocatedActionOccurrence action (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace run))) ->
  (0 active : isLifecycleAction action = True) -> (0 owner : actionOwner action = root) ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal life)
licensedALastRootLifetimes run {root} {comp} birth {action} life active owner =
  case licensedALastLifecycleSite (locatedActionOrdinal life) action
    (trans (sym (cong (wordSlot (locatedActionOrdinal life)) (licensedALastReadsWord run))) (locatedWordSlot life)) active of
    (ownerZero, later) =>
      case licensedALastRootSite (locatedActionOrdinal birth) root comp
        (trans (sym (cong (wordSlot (locatedActionOrdinal birth)) (licensedALastReadsWord run))) (locatedWordSlot birth)) of
        Left (birthZero, _) => replace {p = \n => LT n (locatedActionOrdinal life)} (sym birthZero) later
        Right (Left (_, rootFour)) => absurd (trans (sym ownerZero) (trans owner rootFour))
        Right (Right (_, rootFive)) => absurd (trans (sym ownerZero) (trans owner rootFive))

||| All FIVE frozen fields discharged on this actual conditioned consumer.
||| The support state is the genuine R27 endpoint. The produced child
||| clause holds for any order only because there is no current ChildOf.
export
0 licensedALastPlacement : {final : SystemState Nat Bool (\key => Unit) Unit String} -> (order : List Nat) ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  (0 braid : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 (controlScheduleRun False)
    (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace run))) ->
  DGamma.CP3.CanonicalInputPlacement Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (registeredState 12) order registeredRun (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace run))
licensedALastPlacement order run braid = DGamma.CP3.MkCanonicalInputPlacement
  (sameExternalOrchestrationTransitiveSpike (fst fixtureDictionaries) (controlScheduleExternal False)
    (braidExternal (fst fixtureDictionaries) braid))
  (\birth => fst (licensedALastProductionBirths run birth))
  (\birth => snd (licensedALastProductionBirths run birth))
  (\birth, life, lifecycle, owner => licensedALastRootLifetimes run birth life lifecycle owner)
  (\n, parent, inOrder, fiber, found, declared => case trans (sym (originalEndpointLookupsAreRoots n fiber found)) declared of Refl impossible)
