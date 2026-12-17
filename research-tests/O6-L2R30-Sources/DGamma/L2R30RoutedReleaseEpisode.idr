module DGamma.L2R30RoutedReleaseEpisode

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionPlanSuccess
import DGamma.L2R18HistoryCut
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30RouteWords
import DGamma.L2R30SourceReleaseTail
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Decompose the *actual* deferred-A route at its final child edge. The
||| pre-A word owns the other sibling checks, and A's declaration is the
||| exact source declaration passed in, not a new selected component.
public export
record LastRoutedLeaf (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner, a : name) (ambient : world) (source : Registry name key value world error)
  (sourceA : Fiber name key value world error) (siblings : List name) (roots : List (name, Component key value world error))
  (final : SystemState name key value world error)
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [a]) roots final) where
  constructor MkLastRoutedLeaf
  atA : Registry name key value world error
  beforeA : Transitions (MkSystemState ambient source) (MkSystemState ambient atA)
  0 retainedALookup : lookupFiber @{ne} a atA = Just sourceA
  0 retainedAParent : fiberParent sourceA = ChildOf owner
  0 lastCheck : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (ORemove a) (MkSystemState ambient atA) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} a atA))
  afterARoots : RootRoute {name} {key} {world} {error} {value} ne ke roots (MkSystemState ambient (deleteBinding @{ne} a atA)) final
  0 previousOwned : ActorLifecycleOnlyExtended ne owner beforeA
  0 previousInstalled : InstalledTrace name key world error value ne ke owner beforeA
  0 previousCount : transitionCount beforeA = length siblings
  0 routedExactSplit : appendTransitions beforeA
    (MoreTransitions (Fired ne ke (ORemove a) ORemoveTag lastCheck) (rootRouteTrace afterARoots)) = releaseRouteTrace run

||| Follow the produced route, preserving A's original binding and every
||| sibling's native ownership. No guessed final cut or checked suffix.
export
0 splitLastRoutedLeaf : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, a : name) -> (ambient : world) -> (source : Registry name key value world error) ->
  (siblings : List name) -> {roots : List (name, Component key value world error)} -> {final : SystemState name key value world error} ->
  (aReady : ReadyLeaf name key world error value ne owner a source) ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source siblings ->
  (0 uniqueA : Not (Elem a siblings)) -> (0 installed : installedAt {name} {key} {world} {error} {value} @{ne} owner (MkSystemState ambient source) = True) ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [a]) roots final) ->
  LastRoutedLeaf name key world error value ne ke owner a ambient source (leafFiber aReady) siblings roots final run
splitLastRoutedLeaf {name} {key} {world} {error} {value} ne ke owner a ambient source [] {roots} {final} aReady LeafRosterEnd uniqueA installed
  (ReleaseStep _ last remaining) =
  onReleaseBoundary {name} {key} {world} {error} {value} {ne} {ke} {ambient} {source = deleteBinding @{ne} a source} {roots} {final} (\after => LastRoutedLeaf name key world error value ne ke owner a ambient source
    (leafFiber aReady) [] roots final (ReleaseStep {name} {key} {world} {error} {value} {ne} {ke} {ambient} {source} a last after)) remaining
    (\births => MkLastRoutedLeaf source NoTransitions (leafFound aReady) (leafParent aReady) last births
      ExtendedLifecycleEnd (InstalledEnd installed) Refl Refl)
splitLastRoutedLeaf {name} {key} {world} {error} {value} ne ke owner a ambient source (b :: siblings) aReady
  (LeafRosterMore hereB fresh rest) uniqueA installed (ReleaseStep _ checked later) =
  case splitLastRoutedLeaf ne ke owner a ambient (deleteBinding @{ne} b source) siblings
    (MkReadyLeaf (leafFiber aReady) (trans (lookupDeleteOther @{ne} a b apart source) (leafFound aReady)) (leafParent aReady)
      (leafRetired aReady) (leafInactive aReady) (hasChildDeleteFalse ne a b source (leafChildless aReady)))
    (rosterAfterDelete ne owner b source fresh rest) (\hit => uniqueA (There hit))
    (installedAfterNonLife ne ke owner (ORemove b) ORemoveTag (MkSystemState ambient source)
      (MkSystemState ambient (deleteBinding @{ne} b source)) Refl checked installed) later of
    MkLastRoutedLeaf boundary before found parent last births owned install count exact =>
      MkLastRoutedLeaf boundary (MoreTransitions first before) found parent last births
        (ExtendedChildRemoveStep first before b (leafFiber hereB) (leafFound hereB) (leafParent hereB) Refl owned)
        (InstalledStep (ORemove b) ORemoveTag checked before installed install) (cong S count) (cong (MoreTransitions first) exact)
  where
    0 apart : Not (a = b)
    apart eq = uniqueA (replace {p = \n => Elem n (b :: siblings)} (sym eq) Here)
    first : Transition {name} {key} {world} {error} {value}
      (MkSystemState ambient source) (MkSystemState ambient (deleteBinding @{ne} b source))
    first = Fired ne ke (ORemove b) ORemoveTag checked

||| Authenticated already executed owner core down to the common cut. The
||| prefix may contain earlier root inputs; there is no foreign birth in
||| this actor's core. The first Begin is real and activity is not a label.
public export
record OpenBeforeSiblingReleases (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (initial, cut : SystemState name key value world error) where
  constructor MkOpenBeforeSiblingReleases
  priorState, openedState : SystemState name key value world error
  priorNative : Transitions initial priorState
  openedNative : BeginStep ne ke owner priorState openedState
  ownerBody : Transitions openedState cut
  0 noEarlierOwnerLifecycle : NoLifecycleBy owner priorNative
  0 ownerBodyGrammar : ActorLifecycleOnlyExtended ne owner ownerBody
  0 ownerEarlierLife : EarlierNativeLife owner ownerBody
  0 ownerInstalled : InstalledTrace name key world error value ne ke owner ownerBody

||| Preserve the authentic older lifecycle witness when the actual native
||| child spine is appended; no lifecycle witness is synthesized there.
export
0 keepLifeBeforeReleaseSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {start, cut, end : SystemState name key value world error} ->
  {pre : Transitions start cut} -> (tail : Transitions cut end) ->
  (0 before : EarlierNativeLife owner pre) -> EarlierNativeLife owner (appendTransitions pre tail)
keepLifeBeforeReleaseSuffix tail (EarlierLifeHere step rest life owner) =
  EarlierLifeHere step (appendTransitions rest tail) life owner
keepLifeBeforeReleaseSuffix tail (EarlierLifeThere step rest) = EarlierLifeThere step (keepLifeBeforeReleaseSuffix tail rest)

||| Assemble a fully source-identified release-ending episode and its
||| terminal root group from a native route where A was deferred. The old
||| core is unchanged, and the shared key belongs to the original A binding.
export
0 attachRoutedLastLeaf : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, a, seed : name) -> (comp : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) -> (siblings : List name) ->
  {roots : List (name, Component key value world error)} -> {initial, final : SystemState name key value world error} ->
  (stem : OpenBeforeSiblingReleases name key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (aReady : ReadyLeaf name key world error value ne owner a source) ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source siblings -> (0 uniqueA : Not (Elem a siblings)) ->
  (shared : key) -> (0 fromA : Elem shared (dependencies (componentProvisions (fiberComponent (leafFiber aReady))))) ->
  (0 fromSeed : Elem shared (dependencies (componentProvisions comp))) ->
  (run : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [a]) ((seed, comp) :: roots) final) ->
  (0 active : supportedActiveAt {name} {key} {world} {error} {value} @{ne} owner final = True) ->
  RootTailAttachment name key world error value ne ke owner
    (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
      (releaseRouteTrace run))
attachRoutedLastLeaf {name} {key} {world} {error} {value} ne ke owner a seed comp ambient source siblings {roots} {initial} {final}
  stem aReady roster uniqueA shared fromA fromSeed run active =
  assemble (splitLastRoutedLeaf ne ke owner a ambient source siblings aReady roster uniqueA
    (installedAtTraceEnd (ownerInstalled stem)) run)
  where
    0 assemble : LastRoutedLeaf name key world error value ne ke owner a ambient source (leafFiber aReady) siblings ((seed, comp) :: roots) final run ->
      RootTailAttachment name key world error value ne ke owner
        (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
          (releaseRouteTrace run))
    assemble (MkLastRoutedLeaf atRelease before found parent last births owned install count exact) =
      replace {p = RootTailAttachment name key world error value ne ke owner} sameRun
        (attachOwnedReleaseRoute ne ke owner seed comp releaseEpisode births active)
      where
        0 releaseEpisode : ReleaseEpisode name key world error value ne ke owner comp initial
          (MkSystemState ambient (deleteBinding @{ne} a atRelease))
        releaseEpisode = MkReleaseEpisode (priorState stem) (openedState stem) (MkSystemState ambient atRelease)
          (priorNative stem) (openedNative stem) (appendTransitions (ownerBody stem) before)
          a (leafFiber aReady) shared last (noEarlierOwnerLifecycle stem)
          (appendOwnedReleaseTrace before (ownerBodyGrammar stem) owned)
          (keepLifeBeforeReleaseSuffix before (ownerEarlierLife stem))
          (appendInstalledTrace (ownerBody stem) before (ownerInstalled stem) install)
          found parent fromA fromSeed
        0 sameRun : appendTransitions (episodePrefixTrace releaseEpisode) (rootRouteTrace births) =
          appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
            (releaseRouteTrace run)
        sameRun = trans (appendTransitionsAssociative (priorNative stem)
          (MoreTransitions (beginTransition (openedNative stem)) (releaseCore releaseEpisode)) (rootRouteTrace births))
          (trans (cong (\segment => appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) segment))
            (trans (appendTransitionsAssociative (appendTransitions (ownerBody stem) before)
                (MoreTransitions (releaseEdge releaseEpisode) NoTransitions) (rootRouteTrace births))
              (trans (appendTransitionsAssociative (ownerBody stem) before (MoreTransitions (releaseEdge releaseEpisode) (rootRouteTrace births)))
                (cong (appendTransitions (ownerBody stem)) exact))))
            (sym (appendTransitionsAssociative (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))
              (releaseRouteTrace run))))

||| A finite source-only scheduling/attachment theorem. The native route
||| starts A-first; the scheduler outputs A-last, an actual indexed braid,
||| and the local frozen attached block plus inherited release maximum.
||| No target run, phase, or bundle is given. General global placement and
||| commutation with other control/lifecycle shapes are deliberately absent.
export
0 deferAndAttachOwnedRoots : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, a, seed : name) -> (comp : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) -> (siblings : List name) ->
  {roots : List (name, Component key value world error)} -> {initial, final : SystemState name key value world error} ->
  (stem : OpenBeforeSiblingReleases name key world error value ne ke owner initial (MkSystemState ambient source)) ->
  (aReady : ReadyLeaf name key world error value ne owner a source) ->
  (roster : LeafRoster {name} {key} {world} {error} {value} ne owner source siblings) -> (0 uniqueA : Not (Elem a siblings)) ->
  (shared : key) -> (0 fromA : Elem shared (dependencies (componentProvisions (fiberComponent (leafFiber aReady))))) ->
  (0 fromSeed : Elem shared (dependencies (componentProvisions comp))) ->
  (original : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (a :: siblings) ((seed, comp) :: roots) final) ->
  (0 originalActive : supportedActiveAt {name} {key} {world} {error} {value} @{ne} owner final = True) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (destination : SystemState name key value world error **
    reordered : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source (siblings ++ [a]) ((seed, comp) :: roots) destination **
    (ReleaseBraid {name} {key} {world} {error} {value} ne (length siblings) {start = initial}
      (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
        (releaseRouteTrace original))
      (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
        (releaseRouteTrace reordered)),
     RootTailAttachment name key world error value ne ke owner
       (appendTransitions (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem)))
         (releaseRouteTrace reordered))))
deferAndAttachOwnedRoots ne ke owner a seed comp ambient source siblings stem aReady roster uniqueA shared fromA fromSeed original originalActive valid =
  case deferRelease ne ke owner ambient source a siblings original aReady roster uniqueA valid of
    (destination ** route ** connected) =>
      (destination ** route **
        (braidWithNativePrefix (appendTransitions (priorNative stem) (MoreTransitions (beginTransition (openedNative stem)) (ownerBody stem))) connected,
         attachRoutedLastLeaf ne ke owner a seed comp ambient source siblings stem aReady roster uniqueA shared fromA fromSeed route
           (trans (sym (activeByExtensional ne owner (braidExtensional ne connected))) originalActive)))
