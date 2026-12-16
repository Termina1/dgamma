module DGamma.L2R32ReleasePhaseFrame

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R18ReleaseInterval
import DGamma.L2R18HistoryCut
import DGamma.L2R21Episode
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R31QuietPrefix
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

import DGamma.Metatheory

%default total
%unbound_implicits off

||| Joint structural episode and physical cut on the actual reached chain.
||| No preceding-root phase/anchor or target placement is stored here.
public export
record RoutedReleasePhaseFrame (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner, seed : name) (comp : Component key value world error)
  (roots : List (name, Component key value world error))
  {initial, final : SystemState name key value world error} (whole : Transitions initial final) (anchor : Nat) where
  constructor MkRoutedReleasePhaseFrame
  rootBoundary : SystemState name key value world error
  reachedEpisode : ReleaseEpisode name key world error value ne ke owner comp initial rootBoundary
  reachedRoots : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) rootBoundary final
  0 reachedSplit : appendTransitions (episodePrefixTrace reachedEpisode) (rootRouteTrace reachedRoots) = whole
  0 reachedCut : transitionCount (episodePrefixTrace reachedEpisode) = anchor

||| Reify the producer's actual last-remove/terminal-root split with an
||| exact count of the whole intervening sibling removal segment.
export
0 frameActualReleasePhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child, seed : name) -> (comp : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (siblings : List name) -> {roots : List (name, Component key value world error)} ->
  {initial, final : SystemState name key value world error} ->
  (stem : OpenBeforeSiblingReleases name key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (fiber : Fiber name key value world error) -> (shared : key) ->
  (0 fromChild : Elem shared (dependencies (componentProvisions (fiberComponent fiber)))) ->
  (0 fromRoot : Elem shared (dependencies (componentProvisions comp))) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [child]) ((seed, comp) :: roots) final) ->
  (0 split : LastRoutedLeaf name key world error value ne ke owner child ambient source fiber siblings ((seed, comp) :: roots) final route) ->
  RoutedReleasePhaseFrame name key world error value ne ke owner seed comp roots
    (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))) (releaseRouteTrace route))
    (transitionCount (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))) + length (siblings ++ [child]))
frameActualReleasePhase {name} {key} {world} {error} {value} ne ke owner child seed comp ambient source siblings {roots} {initial} {final}
  stem fiber shared fromChild fromRoot route (MkLastRoutedLeaf atRelease before found parent last births owned install count exact) =
  MkRoutedReleasePhaseFrame _ episode births exactWhole exactCut
  where
    0 common : Transitions initial (MkSystemState ambient source)
    common = appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))
    0 episode : ReleaseEpisode name key world error value ne ke owner comp initial
      (MkSystemState {name} {key} {world} {error} {value} ambient (deleteBinding @{ne} child atRelease))
    episode = MkReleaseEpisode (priorState stem) (openedState stem) (MkSystemState ambient atRelease)
      (priorNative stem) (openedNative stem) (appendTransitions (ownerBody stem) before) child fiber shared last (noEarlierOwnerLifecycle stem)
      (appendOwnedReleaseTrace before (ownerBodyGrammar stem) owned) (keepLifeBeforeReleaseSuffix before (ownerEarlierLife stem))
      (appendInstalledTrace (ownerBody stem) before (ownerInstalled stem) install) found parent fromChild fromRoot
    0 beforeExact : appendTransitions common before = beforeEpisodeRelease episode
    beforeExact = appendTransitionsAssociative (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)) before
    0 episodeAsAppend : appendTransitions (beforeEpisodeRelease episode) (MoreTransitions (releaseEdge episode) NoTransitions) = episodePrefixTrace episode
    episodeAsAppend = appendTransitionsAssociative (priorNative stem)
      (MoreTransitions (beginTransition (openedNative stem)) (appendTransitions (ownerBody stem) before))
      (MoreTransitions (releaseEdge episode) NoTransitions)
    0 exactWhole : appendTransitions (episodePrefixTrace episode) (rootRouteTrace births) = appendTransitions common (releaseRouteTrace route)
    exactWhole = trans (cong (\tape => appendTransitions tape (rootRouteTrace births))
      (trans (sym episodeAsAppend) (cong (\tape => appendTransitions tape (MoreTransitions (releaseEdge episode) NoTransitions)) (sym beforeExact))))
      (trans (appendTransitionsAssociative (appendTransitions common before) (MoreTransitions (releaseEdge episode) NoTransitions) (rootRouteTrace births))
        (trans (appendTransitionsAssociative common before (MoreTransitions (releaseEdge episode) (rootRouteTrace births)))
          (cong (appendTransitions common) exact)))
    0 exactCut : transitionCount (episodePrefixTrace episode) = transitionCount common + length (siblings ++ [child])
    exactCut = trans (physicalLastEpisodeSlot episode)
      (trans (cong S (trans (sym (cong transitionCount beforeExact))
        (trans (releaseAppendCount common before) (cong (transitionCount common +) count))))
        (trans (plusSuccRightSucc (transitionCount common) (length siblings))
          (cong (transitionCount common +) (sym (oneSibling siblings)))))
      where
        0 oneSibling : (earlier : List name) -> length (earlier ++ [child]) = S (length earlier)
        oneSibling [] = Refl
        oneSibling (_ :: earlier) = cong S (oneSibling earlier)

||| Apply frame construction to the actual reached route, whose roster is
||| the original held leaf roster. Uses only native position and ownership.
export
0 frameOnReachedRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child, seed : name) -> (comp : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (siblings : List name) -> {roots : List (name, Component key value world error)} ->
  {initial, final : SystemState name key value world error} ->
  (stem : OpenBeforeSiblingReleases name key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (held : ReadyLeaf name key world error value ne owner child source) ->
  (roster : LeafRoster {name} {key} {world} {error} {value} ne owner source siblings) -> (0 distinct : Not (Elem child siblings)) ->
  (shared : key) -> (0 fromChild : Elem shared (dependencies (componentProvisions (fiberComponent (leafFiber held))))) ->
  (0 fromRoot : Elem shared (dependencies (componentProvisions comp))) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [child]) ((seed, comp) :: roots) final) ->
  RoutedReleasePhaseFrame name key world error value ne ke owner seed comp roots
    (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))) (releaseRouteTrace route))
    (transitionCount (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))) + length (siblings ++ [child]))
frameOnReachedRelease ne ke owner child seed comp ambient source siblings stem held roster distinct shared fromChild fromRoot route =
  frameActualReleasePhase ne ke owner child seed comp ambient source siblings stem (leafFiber held) shared fromChild fromRoot route
    (splitLastRoutedLeaf ne ke owner child ambient source siblings held roster distinct (installedAtTraceEnd (ownerInstalled stem)) route)
