module DGamma.L2R59PlaceSecondRoutedRoot

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R18ReleaseInterval
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32NativeBarriers
import DGamma.L2R32ProductionCut

%default total
%unbound_implicits off

||| The first checked OInsert is a production external-root-input barrier
||| for the second. Its own native check gives freshness and availability,
||| regardless of the declaration test at the earlier release cut.
export
0 placeSecondRoutedRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (firstRoot, nextRoot : name) ->
  (firstComp, nextComp : Component key value world error) ->
  {initial, boundary, routed, final : SystemState name key value world error} ->
  (past : Transitions initial boundary) -> {later : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke
    ((firstRoot, firstComp) :: (nextRoot, nextComp) :: later) boundary routed) ->
  (extra : Transitions routed final) ->
  (birth : LocatedActionOccurrence (OInsert nextRoot Root nextComp)
    (appendTransitions (appendTransitions past (rootRouteTrace route)) extra) **
    (EarliestAvailableRootBirth name key world error value ne ke
      (appendTransitions (appendTransitions past (rootRouteTrace route)) extra) nextRoot nextComp birth,
     lookupFiber {name} {key} {world} {error} {value} @{ne} nextRoot (registry (actionBeforeState birth)) = Nothing,
     locatedActionOrdinal birth = S (transitionCount past)))
placeSecondRoutedRoot {name} {key} {world} {error} {value} ne ke firstRoot nextRoot firstComp nextComp
  {initial} {boundary} {routed} {final} past (RootStep {middle} _ _ first (RootStep {middle = after} _ _ next rest)) extra =
  case nativeProductionRootGuard ne ke nextRoot nextComp middle after OInsertTag next of
    (free, absent) => (birth ** (earliestByImmediateBarrier ne ke birth free
      (AfterProductionBarrier past firstEdge (Right Refl)), absent, atSecond))
  where
    0 firstEdge : Transition boundary middle
    firstEdge = Fired ne ke (OInsert firstRoot Root firstComp) OInsertTag first

    0 nextEdge : Transition middle after
    nextEdge = Fired ne ke (OInsert nextRoot Root nextComp) OInsertTag next

    0 birth : LocatedActionOccurrence (OInsert nextRoot Root nextComp)
      (appendTransitions (appendTransitions past (MoreTransitions firstEdge
        (MoreTransitions nextEdge (rootRouteTrace rest)))) extra)
    birth = MkLocatedActionOccurrence middle after (appendTransitions past (MoreTransitions firstEdge NoTransitions))
      nextEdge (appendTransitions (rootRouteTrace rest) extra) Refl
      (trans (appendTransitionsAssociative past (MoreTransitions firstEdge NoTransitions)
        (MoreTransitions nextEdge (appendTransitions (rootRouteTrace rest) extra)))
        (sym (appendTransitionsAssociative past (MoreTransitions firstEdge (MoreTransitions nextEdge (rootRouteTrace rest))) extra)))

    0 atSecond : locatedActionOrdinal birth = S (transitionCount past)
    atSecond = trans (releaseAppendCount past (MoreTransitions firstEdge NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount past) 0)) (cong S (plusZeroRightNeutral (transitionCount past))))
