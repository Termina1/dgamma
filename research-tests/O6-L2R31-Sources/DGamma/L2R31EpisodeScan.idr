module DGamma.L2R31EpisodeScan

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R7Classifier
import DGamma.L2R8NativeWords
import DGamma.L2R18ReleaseInterval
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R31TerminalCatalog
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic episode prefix reified at the final remove. A scan of
||| that actual declared-key overlap hits exactly its final physical slot.
public export
record EpisodeNativeStem (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (comp : Component key value world error)
  {initial, boundary : SystemState name key value world error} (pre : Transitions initial boundary) where
  constructor MkEpisodeNativeStem
  stemTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre
  stemFinalSlot : Nat
  0 stemCutExact : transitionCount pre = S stemFinalSlot
  0 stemReleaseHit : Elem stemFinalSlot (scanReleaseOrdinals ne ke comp 0 (transitionCount pre) stemTrail)

||| No seed/key/word is decoded from an arbitrary RootTailAttachment:
||| the final checked ORemove and both declared-key memberships are taken
||| from the original ReleaseEpisode.
export
0 scanReleasedEpisode : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (comp : Component key value world error) ->
  {initial, boundary : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  EpisodeNativeStem name key world error value ne ke comp (episodePrefixTrace episode)
scanReleasedEpisode {name} {key} {world} {error} {value} ne ke owner comp {initial} {boundary} episode =
  replace {p = EpisodeNativeStem name key world error value ne ke comp} exact
    (MkEpisodeNativeStem base slot count
      (replace {p = \bound => Elem slot (scanReleaseOrdinals ne ke comp 0 bound base)} (sym count)
        (physicalLastReleaseHit ne ke comp (beforeEpisodeRelease episode) (releaseEdge episode)
          (observedDeclaredChildRelease ne ke owner (childRemoved episode) comp (beforeRemove episode)
            (activeDeclaration episode) (releasedProvision episode) (removalSourceLookup episode) (ownRemovedChild episode)
            (childHadKey episode) (rootWantsKey episode)))))
  where
    0 tape : Transitions initial boundary
    tape = appendTransitions (beforeEpisodeRelease episode) (MoreTransitions (releaseEdge episode) NoTransitions)
    0 base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value tape
    base = endingEdgeTrail (beforeEpisodeRelease episode) (releaseEdge episode)
    0 exact : tape = episodePrefixTrace episode
    exact = appendTransitionsAssociative (priorToBegin episode)
      (MoreTransitions (beginTransition (checkedBegin episode)) (beforeRelease episode))
      (MoreTransitions (releaseEdge episode) NoTransitions)
    0 slot : Nat
    slot = transitionCount (beforeEpisodeRelease episode)
    0 count : transitionCount tape = S slot
    count = trans (releaseAppendCount (beforeEpisodeRelease episode) (MoreTransitions (releaseEdge episode) NoTransitions))
      (trans (sym (plusSuccRightSucc slot 0)) (cong S (plusZeroRightNeutral slot)))

||| The native scan on exactly the original episode and actual root route.
export
0 routedEpisodeTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots boundary final) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
    (appendTransitions (episodePrefixTrace episode) (rootRouteTrace route))
routedEpisodeTrail ne ke owner comp episode route =
  appendAvailability (stemTrail (scanReleasedEpisode ne ke owner comp episode)) (nativeTrailOfChain (rootRouteTrace route))

||| Exact fiber enumeration from the original authenticated episode and
||| its real nonempty root-only route. No external scan premise.
export
0 routedEpisodeFiber : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  placedRootsAt ne ke (routedEpisodeTrail ne ke owner comp episode route) (transitionCount (episodePrefixTrace episode)) =
    rootSpecCatalog (transitionCount (episodePrefixTrace episode)) ((seed, comp) :: roots)
routedEpisodeFiber {name} {key} {world} {error} {value} ne ke owner seed comp {initial} {boundary} episode route =
  exactTerminalAnchorFiber ne ke seed comp (stemTrail stem) route (stemFinalSlot stem) (stemCutExact stem) (stemReleaseHit stem)
  where
    0 stem : EpisodeNativeStem name key world error value ne ke comp (episodePrefixTrace episode)
    stem = scanReleasedEpisode ne ke owner comp episode

||| Reveal exactly how the native scan is stitched, without changing its
||| terminal transition index or invoking a separate normalization.
export
0 routedEpisodeTrailEquation : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots boundary final) ->
  routedEpisodeTrail ne ke owner comp episode route =
    appendAvailability (stemTrail (scanReleasedEpisode ne ke owner comp episode)) (nativeTrailOfChain (rootRouteTrace route))
routedEpisodeTrailEquation ne ke owner comp episode route = Refl
