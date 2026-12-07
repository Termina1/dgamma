module DGamma.L2R21Episode

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R18HistoryCut
import DGamma.L2R18ReleaseInterval
import DGamma.L2R5Extensional
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Source-local episode data ending at the release. The released fiber and
||| shared key are known at the *source* of ORemove, not after moving a root.
||| No candidate placement, attached block, catalog or target is an input.
public export
record ReleaseEpisode (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  (component : Component key value world error)
  (initial, boundary : SystemState name key value world error) where
  constructor MkReleaseEpisode
  beforeBegin, afterBegin, beforeRemove : SystemState name key value world error
  priorToBegin : Transitions initial beforeBegin
  checkedBegin : BeginStep nameEq keyEq actor beforeBegin afterBegin
  beforeRelease : Transitions afterBegin beforeRemove
  childRemoved : name
  activeDeclaration : Fiber name key value world error
  releasedProvision : key
  0 checkedRemove : checkedApplyAction @{nameEq} @{keyEq} (ORemove childRemoved) beforeRemove = Just (ORemoveTag, boundary)
  0 noPriorLife : NoLifecycleBy actor priorToBegin
  0 nativeCoreOwned : ActorLifecycleOnlyExtended nameEq actor beforeRelease
  0 earlierOwnLife : EarlierNativeLife actor beforeRelease
  0 nativeCoreInstalled : InstalledTrace name key world error value nameEq keyEq actor beforeRelease
  0 removalSourceLookup : lookupFiber @{nameEq} childRemoved (registry beforeRemove) = Just activeDeclaration
  0 ownRemovedChild : fiberParent activeDeclaration = ChildOf actor
  0 childHadKey : Elem releasedProvision (dependencies (componentProvisions (fiberComponent activeDeclaration)))
  0 rootWantsKey : Elem releasedProvision (dependencies (componentProvisions component))

public export
releaseEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  Transition (beforeRemove source) boundary
releaseEdge {nameEq} {keyEq} source = Fired nameEq keyEq (ORemove (childRemoved source)) ORemoveTag (checkedRemove source)

public export
releaseCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  Transitions (afterBegin source) boundary
releaseCore source = appendTransitions (beforeRelease source) (MoreTransitions (releaseEdge source) NoTransitions)

public export
episodePrefixTrace : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary -> Transitions initial boundary
episodePrefixTrace source = appendTransitions (priorToBegin source)
  (MoreTransitions (beginTransition (checkedBegin source)) (releaseCore source))

||| The actual release is physically last, with the original source lookup.
public export
0 episodeLocalRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  DGamma.L2R3Attached.AttachedRelease name key world error value nameEq actor (releaseCore source) component
episodeLocalRelease {boundary} source = DGamma.L2R3Attached.MkAttachedRelease (childRemoved source) (activeDeclaration source)
  (MkLocatedActionOccurrence (beforeRemove source) boundary (beforeRelease source) (releaseEdge source) NoTransitions Refl Refl)
  (removalSourceLookup source) (ownRemovedChild source) (releasedProvision source) (childHadKey source) (rootWantsKey source)

public export
0 episodeOwnedCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  ActorLifecycleOnlyExtended nameEq actor (releaseCore source)
episodeOwnedCore source = appendOwnedReleaseTrace (MoreTransitions (releaseEdge source) NoTransitions) (nativeCoreOwned source)
  (ExtendedChildRemoveStep (releaseEdge source) NoTransitions (childRemoved source) (activeDeclaration source)
    (removalSourceLookup source) (ownRemovedChild source) Refl ExtendedLifecycleEnd)

||| Recover the strict local earlier-life bound, not a phase-acceptance bit.
public export
0 episodeLifeBeforeRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  (action : Action name key value world error **
    (occurrence : LocatedActionOccurrence action (releaseCore source) **
      (isLifecycleAction action = True, actionOwner action = actor,
       LT (locatedActionOrdinal occurrence) (locatedActionOrdinal (DGamma.L2R3Attached.AttachedRelease.releaseOccurrence (episodeLocalRelease source))))))
episodeLifeBeforeRelease source = locateEarlierNativeLife (releaseEdge source) (earlierOwnLife source)

||| Orchestration cannot open or close the installed lifecycle boundary.
public export
0 installedAfterNonLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (before, afterState : SystemState name key value world error) ->
  (0 notLife : isLifecycleAction action = False) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 installed : installedAt @{nameEq} actor before = True) -> installedAt @{nameEq} actor afterState = True
installedAfterNonLife nameEq keyEq actor action tag before afterState notLife checked installed =
  preserve (installationEvolutionStep nameEq keyEq actor action tag before afterState checked) notLife
  where
    0 preserve : {actual : Action name key value world error} -> {kind : RuleTag} ->
      InstallationEvolution name key world error value nameEq keyEq actor before afterState actual kind ->
      (0 notLifecycle : isLifecycleAction actual = False) -> installedAt @{nameEq} actor afterState = True
    preserve (RemainedUninstalled absent _) _ = absurd (trans (sym absent) installed)
    preserve (RemainedInstalled _ later) _ = later
    preserve OpenedInstallation Refl impossible
    preserve ClosedInstallation Refl impossible

public export
0 installedAtTraceEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  InstalledTrace name key world error value nameEq keyEq actor trace -> installedAt @{nameEq} actor last = True
installedAtTraceEnd (InstalledEnd finalCheck) = finalCheck
installedAtTraceEnd (InstalledStep action tag checked rest startCheck tail) = installedAtTraceEnd tail

public export
0 episodeInstalledCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  InstalledTrace name key world error value nameEq keyEq actor (releaseCore source)
episodeInstalledCore {nameEq} {keyEq} {actor} {boundary} source =
  appendInstalledTrace (beforeRelease source) (MoreTransitions (releaseEdge source) NoTransitions) (nativeCoreInstalled source)
    (InstalledStep (ORemove (childRemoved source)) ORemoveTag (checkedRemove source) NoTransitions
      (installedAtTraceEnd (nativeCoreInstalled source))
      (InstalledEnd (installedAfterNonLife nameEq keyEq actor (ORemove (childRemoved source)) ORemoveTag
        (beforeRemove source) boundary Refl (checkedRemove source) (installedAtTraceEnd (nativeCoreInstalled source)))))

||| Transfer final activity pointwise, without an equality of native states.
public export
0 activeByExtensional : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (nameEq : DecEq name) -> (actor : name) ->
  (0 same : RegistryExtensional name key world error value nameEq first last) ->
  supportedActiveAt @{nameEq} actor first = supportedActiveAt @{nameEq} actor last
activeByExtensional {name} {key} {world} {error} {value} {first} {last} nameEq actor same =
  observe (lookupFiber @{nameEq} actor (registry first)) Refl Refl
  where
    0 observe : (found : Maybe (Fiber name key value world error)) ->
      (0 leftSeen : lookupFiber @{nameEq} actor (registry first) = found) ->
      (0 hold : found = lookupFiber @{nameEq} actor (registry first)) ->
      supportedActiveAt @{nameEq} actor first = supportedActiveAt @{nameEq} actor last
    observe Nothing leftSeen hold = rewrite leftSeen in
      rewrite sym (trans hold (extensionalLookup {name} {key} {world} {error} {value} same actor)) in Refl
    observe (Just fiber) leftSeen hold = rewrite leftSeen in
      rewrite sym (trans hold (extensionalLookup {name} {key} {world} {error} {value} same actor)) in Refl

||| Every native Retire suffix is lifecycle-free, independently of its actor.
public export
0 retireTailNoLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} -> {n : Nat} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (actor : name) -> RetireSpine nameEq keyEq root owner n trace -> NoLifecycleBy actor trace
retireTailNoLife actor (RetireEmpty _) = NoLifecycleByEnd
retireTailNoLife actor (RetireSnoc earlier latest) =
  extend (retireTailNoLife actor earlier) (foreignRetireEdge latest)
    (\life, same => absurd life)
  where
    0 extend : {start, cut, end : SystemState name key value world error} -> {pre : Transitions start cut} ->
      NoLifecycleBy actor pre -> (edge : Transition cut end) ->
      (0 notOwned : isLifecycleAction (transitionAction edge) = True -> Not (transitionActor edge = actor)) ->
      NoLifecycleBy actor (appendTransitions pre (MoreTransitions edge NoTransitions))
    extend NoLifecycleByEnd edge notOwned = NoLifecycleByStep edge NoTransitions notOwned NoLifecycleByEnd
    extend (NoLifecycleByStep step rest other later) edge notOwned =
      NoLifecycleByStep step (appendTransitions rest (MoreTransitions edge NoTransitions)) other (extend later edge notOwned)

||| The suffix stays literally the same while splitting off the attached body.
public export
0 episodeAttachSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary, end, last : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  (bundle : Transitions boundary end) -> (suffix : Transitions end last) ->
  appendTransitions (priorToBegin source) (MoreTransitions (beginTransition (checkedBegin source))
    (appendTransitions (appendTransitions (releaseCore source) bundle) suffix)) =
  appendTransitions (episodePrefixTrace source) (appendTransitions bundle suffix)
episodeAttachSplit source bundle suffix =
  trans (cong (\rest => appendTransitions (priorToBegin source) (MoreTransitions (beginTransition (checkedBegin source)) rest))
    (appendTransitionsAssociative (releaseCore source) bundle suffix))
    (sym (appendTransitionsAssociative (priorToBegin source)
      (MoreTransitions (beginTransition (checkedBegin source)) (releaseCore source)) (appendTransitions bundle suffix)))

public export
0 episodePhysicalCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  transitionCount (episodePrefixTrace source) = transitionCount (priorToBegin source) + S (transitionCount (releaseCore source))
episodePhysicalCut source = releaseAppendCount (priorToBegin source) (MoreTransitions (beginTransition (checkedBegin source)) (releaseCore source))

||| Attach an independently constructed ordered birth suffix at the exact
||| physical release cut. This does not claim existence of that suffix.
public export
0 attachBirthBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary, end, last : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  (bundle : Transitions boundary end) -> (suffix : Transitions end last) ->
  (0 ordered : DGamma.L2R3Attached.OrderedForcedRootBundle nameEq actor (releaseCore source) [] bundle) ->
  (0 bundleInstalled : InstalledTrace name key world error value nameEq keyEq actor bundle) ->
  (0 noLaterLife : NoLifecycleBy actor suffix) -> (0 finalActive : supportedActiveAt @{nameEq} actor last = True) ->
  LocatedOpenEpisodeBlockAttached name key world error value nameEq keyEq actor
    (appendTransitions (episodePrefixTrace source) (appendTransitions bundle suffix))
attachBirthBody {end} source bundle suffix ordered bundleInstalled noLaterLife finalActive =
  MkLocatedOpenEpisodeBlockAttached (beforeBegin source) (afterBegin source) end (priorToBegin source)
    (checkedBegin source) (appendTransitions (releaseCore source) bundle)
    (appendInstalledTrace (releaseCore source) bundle (episodeInstalledCore source) bundleInstalled)
    (AttachedWithRoots (releaseCore source) (episodeOwnedCore source) bundle ordered)
    suffix (noPriorLife source) noLaterLife finalActive (episodeAttachSplit source bundle suffix)

||| Original episode ending at ORemove, before any normalization. The
||| entire original suffix remains outside the body and is the literal index.
public export
0 originalReleaseBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} -> {component : Component key value world error} ->
  {initial, boundary, last : SystemState name key value world error} ->
  (source : ReleaseEpisode name key world error value nameEq keyEq actor component initial boundary) ->
  (suffix : Transitions boundary last) ->
  (0 noLaterLife : NoLifecycleBy actor suffix) -> (0 finalActive : supportedActiveAt @{nameEq} actor last = True) ->
  LocatedOpenEpisodeBlockAttached name key world error value nameEq keyEq actor
    (appendTransitions (episodePrefixTrace source) suffix)
originalReleaseBlock {boundary} source suffix noLaterLife finalActive =
  MkLocatedOpenEpisodeBlockAttached (beforeBegin source) (afterBegin source) boundary (priorToBegin source)
    (checkedBegin source) (releaseCore source) (episodeInstalledCore source)
    (AttachedWithoutRoots (releaseCore source) (episodeOwnedCore source)) suffix (noPriorLife source) noLaterLife finalActive
    (sym (appendTransitionsAssociative (priorToBegin source) (MoreTransitions (beginTransition (checkedBegin source))
      (releaseCore source)) suffix))
