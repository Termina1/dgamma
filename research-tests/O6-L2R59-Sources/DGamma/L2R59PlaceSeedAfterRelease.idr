module DGamma.L2R59PlaceSeedAfterRelease

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R21Episode
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30SourceReleaseTail

import DGamma.L2R31QuietPrefix
import DGamma.L2R32NativeBarriers
import DGamma.L2R32ProductionCut

%default total
%unbound_implicits off

||| Place the first checked root exactly at the episode's release cut.
||| The held declaration at the real Remove source excludes every earlier
||| compatible cut. The real OInsert supplies current availability and freshness.
export
0 placeSeedAfterRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) ->
  (comp : Component key value world error) ->
  {initial, boundary, routed, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {later : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: later) boundary routed) ->
  (extra : Transitions routed final) ->
  (birth : LocatedActionOccurrence (OInsert seed Root comp)
    (appendTransitions (appendTransitions (episodePrefixTrace episode) (rootRouteTrace route)) extra) **
    (EarliestAvailableRootBirth name key world error value ne ke
      (appendTransitions (appendTransitions (episodePrefixTrace episode) (rootRouteTrace route)) extra) seed comp birth,
     lookupFiber {name} {key} {world} {error} {value} @{ne} seed (registry (actionBeforeState birth)) = Nothing,
     locatedActionOrdinal birth = transitionCount (episodePrefixTrace episode)))
placeSeedAfterRelease {name} {key} {world} {error} {value} ne ke owner seed comp {initial} {boundary} {routed} {final}
  episode (RootStep {middle} _ _ checked rest) extra =
  case nativeProductionRootGuard ne ke seed comp boundary middle OInsertTag checked of
    (free, absent) => (birth ** (earliestByImmediateBarrier ne ke birth free barrier, absent, Refl))
  where
    0 edge : Transition boundary middle
    edge = Fired ne ke (OInsert seed Root comp) OInsertTag checked

    0 birth : LocatedActionOccurrence (OInsert seed Root comp)
      (appendTransitions (appendTransitions (episodePrefixTrace episode)
        (MoreTransitions edge (rootRouteTrace rest))) extra)
    birth = MkLocatedActionOccurrence boundary middle (episodePrefixTrace episode) edge
      (appendTransitions (rootRouteTrace rest) extra) Refl
      (sym (appendTransitionsAssociative (episodePrefixTrace episode) (MoreTransitions edge (rootRouteTrace rest)) extra))

    0 straight : appendTransitions (beforeEpisodeRelease episode) (MoreTransitions (releaseEdge episode) NoTransitions) =
      episodePrefixTrace episode
    straight = appendTransitionsAssociative (priorToBegin episode)
      (MoreTransitions (beginTransition (checkedBegin episode)) (beforeRelease episode))
      (MoreTransitions (releaseEdge episode) NoTransitions)

    0 barrier : ProductionBirthBarrier ne ke comp (episodePrefixTrace episode)
    barrier = replace {p = ProductionBirthBarrier ne ke comp} straight
      (beforeRemoveBlocksBirth ne ke (childRemoved episode) comp (beforeEpisodeRelease episode)
        (releaseEdge episode) Refl (activeDeclaration episode) (removalSourceLookup episode)
        (releasedProvision episode) (rootWantsKey episode) (childHadKey episode))
