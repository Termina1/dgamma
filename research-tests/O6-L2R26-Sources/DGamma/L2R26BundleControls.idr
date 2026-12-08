module DGamma.L2R26BundleControls

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R7CatalogBirth
import DGamma.L2R18ReleaseInterval
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R22SelectedObservations
import DGamma.L2R23CandidateWord
import DGamma.L2R23ChainWord
import DGamma.L2R24Lifetime
import DGamma.L2R26WordBirth
import DGamma.L2R26StableActivity
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Source-local accumulated membership after the actual ordered birth
||| spine. There is deliberately no accumulator supplied at the wrapper.
public export
0 bundleBirthHistory : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner : name} -> {older : List name} ->
  {coreStart, cut, start, end : SystemState name key value world error} ->
  {core : Transitions coreStart cut} -> {births : Transitions start end} ->
  DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core older births -> List name
bundleBirthHistory {older} DGamma.L2R3Attached.ForcedBundleEnd = older
bundleBirthHistory (DGamma.L2R3Attached.ForcedBundleStep root comp edge rest label why more) = bundleBirthHistory more

||| Frame any native CP3 bundle suffix behind a birth-only ordered prefix,
||| respecting the actual accumulated roots from that precise spine.
export
0 appendAfterOrderedBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner : name} -> {older : List name} ->
  {coreStart, cut, start, end, terminal : SystemState name key value world error} ->
  {core : Transitions coreStart cut} -> {births : Transitions start end} ->
  (ordered : DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core older births) ->
  (controls : Transitions end terminal) ->
  DGamma.CP3.OrderedForcedRootBundle ne owner core (bundleBirthHistory ordered) controls ->
  DGamma.CP3.OrderedForcedRootBundle ne owner core older (appendTransitions births controls)
appendAfterOrderedBirths DGamma.L2R3Attached.ForcedBundleEnd controls tail = tail
appendAfterOrderedBirths {ne} {owner} {core} {older} (DGamma.L2R3Attached.ForcedBundleStep root comp edge rest label why more) controls tail =
  DGamma.CP3.ForcedBundleInsert root comp edge (appendTransitions rest controls) label (reason why)
    (appendAfterOrderedBirths more controls tail)
  where
    0 reason : DGamma.L2R3Attached.AttachedReason ne owner core older comp -> DGamma.CP3.AttachedReason ne owner core older comp
    reason (DGamma.L2R3Attached.KeyReleased packet) = DGamma.CP3.KeyReleased (productionRelease packet)
    reason (DGamma.L2R3Attached.EarlierForcedRoot member) = DGamma.CP3.EarlierForcedRoot member

||| A root chosen by its actual insertion in this bundle, not raw numeric
||| rank or global name membership. Suffix exclusion is a source condition,
||| governing the uninterrupted lifetime of that particular birth.
public export
record BundleOwnedBirth (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (owner, root : name) (comp : Component key value world error)
  {coreStart, cut, start, end : SystemState name key value world error}
  {core : Transitions coreStart cut} {older : List name} {births : Transitions start end}
  (ordered : DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core older births) where
  constructor MkBundleOwnedBirth
  selectedBirth : LocatedActionOccurrence (OInsert root Root comp) births
  0 retainedBundleMember : Elem root (bundleBirthHistory ordered)
  0 currentRootFromBirth : lookupFiber @{ne} root (registry end) = Just (freshFiber comp Root)

||| Every member of the incoming history remains when traversing genuine
||| later ordered births; no history is reconstructed from numeric rank.
export
0 orderedBirthHistoryKeeps : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner, root : name} -> {older : List name} ->
  {coreStart, cut, start, end : SystemState name key value world error} ->
  {core : Transitions coreStart cut} -> {births : Transitions start end} ->
  (ordered : DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core older births) ->
  (0 before : Elem root older) -> Elem root (bundleBirthHistory ordered)
orderedBirthHistoryKeeps DGamma.L2R3Attached.ForcedBundleEnd before = before
orderedBirthHistoryKeeps (DGamma.L2R3Attached.ForcedBundleStep root comp edge rest label why more) before =
  orderedBirthHistoryKeeps more (There before)

||| Read a fresh binding from the actual checked root insertion, across
||| independent lawful reading and writing dictionaries.
export
0 freshLookupAtBundleBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, next : SystemState name key value world error} ->
  (ne : DecEq name) -> (root : name) -> (comp : Component key value world error) ->
  (edge : Transition first next) -> (0 label : transitionAction edge = OInsert root Root comp) ->
  lookupFiber @{ne} root (registry next) = Just (freshFiber comp Root)
freshLookupAtBundleBirth {first} {next} ne root comp (Fired writer ke action tag checked) label = case label of
  Refl => trans (lookupFiberDecEqCoherent ne writer root (registry next))
    (oInsertResultLookup writer ke root Root comp first next tag
      (checkedActionProjects writer ke (OInsert root Root comp) first next tag checked))

||| Preserve the exact birth generation's fiber along later checked
||| births at different names. The guard reads each physical label.
export
0 exactBindingThroughForeign : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (ne : DecEq name) -> (root : name) -> (run : Transitions first end) ->
  (0 foreign : All (\action => Not (root = actionOwner action)) (chainWord run)) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry end) = lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry first)
exactBindingThroughForeign ne root NoTransitions [] = Refl
exactBindingThroughForeign ne root (MoreTransitions (Fired writer ke action tag checked) tail) (distinct :: later) =
  trans (exactBindingThroughForeign ne root tail later)
    (foreignLookupSeenAcrossNative ne root (Fired writer ke action tag checked) distinct)

||| Select the first actual birth of the remaining spine (so it need not
||| be the first in the whole bundle) and prove its real final lookup.
export
0 ownBundleBirthAtHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner : name} -> {older : List name} ->
  {coreStart, cut, start, next, end : SystemState name key value world error} ->
  {core : Transitions coreStart cut} -> {rest : Transitions next end} ->
  (root : name) -> (comp : Component key value world error) -> (edge : Transition start next) ->
  (0 label : transitionAction edge = OInsert root Root comp) ->
  (0 why : DGamma.L2R3Attached.AttachedReason ne owner core older comp) ->
  (tail : DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core (root :: older) rest) ->
  (0 foreign : All (\action => Not (root = actionOwner action)) (chainWord rest)) ->
  BundleOwnedBirth name key world error value ne owner root comp
    (DGamma.L2R3Attached.ForcedBundleStep root comp edge rest label why tail)
ownBundleBirthAtHead {ne} {start} {next} {rest} root comp edge label why tail foreign = MkBundleOwnedBirth
  (MkLocatedActionOccurrence start next NoTransitions edge rest label Refl)
  (orderedBirthHistoryKeeps tail Here)
  (trans (exactBindingThroughForeign ne root rest foreign) (freshLookupAtBundleBirth ne root comp edge label))

||| Reframe that same occurrence under an earlier birth in this same
||| ordered bundle, without changing its final binding or accumulated proof.
export
0 ownBundleBirthUnderHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {owner, selected : name} -> {selectedComp : Component key value world error} -> {older : List name} ->
  {coreStart, cut, start, next, end : SystemState name key value world error} ->
  {core : Transitions coreStart cut} -> {rest : Transitions next end} ->
  (root : name) -> (comp : Component key value world error) -> (edge : Transition start next) ->
  (0 label : transitionAction edge = OInsert root Root comp) ->
  (0 why : DGamma.L2R3Attached.AttachedReason ne owner core older comp) ->
  (tail : DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core (root :: older) rest) ->
  BundleOwnedBirth name key world error value ne owner selected selectedComp tail ->
  BundleOwnedBirth name key world error value ne owner selected selectedComp
    (DGamma.L2R3Attached.ForcedBundleStep root comp edge rest label why tail)
ownBundleBirthUnderHead root comp edge label why tail (MkBundleOwnedBirth (MkLocatedActionOccurrence source target earlier birth later actual split) member found) =
  MkBundleOwnedBirth (MkLocatedActionOccurrence source target (MoreTransitions edge earlier) birth later actual
    (cong (MoreTransitions edge) split)) member found

||| Native Retire/Remove pair; each cut retains the original evaluator
||| guard and actual action, not an assumed unavailable production edge.
public export
0 bundleRootControlTrace : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, last : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) ->
  (0 retireCheck : checkedApplyAction @{ne} @{ke} (ORetire root) first = Just (ORetireTag, mid)) ->
  (0 removeCheck : checkedApplyAction @{ne} @{ke} (ORemove root) mid = Just (ORemoveTag, last)) -> Transitions first last
bundleRootControlTrace ne ke root retireCheck removeCheck = MoreTransitions (Fired ne ke (ORetire root) ORetireTag retireCheck)
  (MoreTransitions (Fired ne ke (ORemove root) ORemoveTag removeCheck) NoTransitions)

||| Frozen CP3 admits these appended controls from authenticated membership
||| in this bundle and the physical fresh/retired root lookups. The wrapper
||| starts from [], so it cannot silently assume cross-bundle history.
export
0 orderedBundleWithOwnControls : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, root : name} -> {comp : Component key value world error} ->
  {coreStart, cut, start, end, mid, last : SystemState name key value world error} ->
  {core : Transitions coreStart cut} -> {births : Transitions start end} ->
  (ordered : DGamma.L2R3Attached.OrderedForcedRootBundle ne owner core [] births) ->
  (0 own : BundleOwnedBirth name key world error value ne owner root comp ordered) ->
  (0 retireCheck : checkedApplyAction @{ne} @{ke} (ORetire root) end = Just (ORetireTag, mid)) ->
  (0 removeCheck : checkedApplyAction @{ne} @{ke} (ORemove root) mid = Just (ORemoveTag, last)) ->
  DGamma.CP3.OrderedForcedRootBundle ne owner core [] (appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck))
orderedBundleWithOwnControls {ne} {ke} {root} {comp} {end} {mid} {last} ordered own retireCheck removeCheck =
  appendAfterOrderedBirths ordered (bundleRootControlTrace ne ke root retireCheck removeCheck)
    (DGamma.CP3.ForcedBundleRetire root (freshFiber comp Root) retiredEdge (MoreTransitions removedEdge NoTransitions)
      (retainedBundleMember own) (currentRootFromBirth own) Refl Refl
      (DGamma.CP3.ForcedBundleRemove root (retireFiber (freshFiber comp Root)) removedEdge NoTransitions
        (retainedBundleMember own) (selectedRetireLookup ne root (freshFiber comp Root) retiredEdge Refl (currentRootFromBirth own))
        Refl Refl DGamma.CP3.ForcedBundleEnd))
  where
    0 retiredEdge : Transition end mid
    retiredEdge = Fired ne ke (ORetire root) ORetireTag retireCheck
    0 removedEdge : Transition mid last
    removedEdge = Fired ne ke (ORemove root) ORemoveTag removeCheck

||| Exact own-bundle order: the genuine selected birth precedes Retire at
||| the first appended ordinal, then Remove. Both suffix occurrences are
||| physical, not a filter over a guessed root word.
public export
record BundleControlLocations (name, key, world, error : Type) (value : key -> Type) (root : name)
  {start, end, last : SystemState name key value world error} (births : Transitions start end) (controls : Transitions end last)
  (comp : Component key value world error) where
  constructor MkBundleControlLocations
  ownedBirthBeforeControls : LocatedActionOccurrence (OInsert root Root comp) births
  nativeRetireControl : LocatedActionOccurrence (ORetire root) (appendTransitions births controls)
  nativeRemoveControl : LocatedActionOccurrence (ORemove root) (appendTransitions births controls)
  0 retireControlAt : locatedActionOrdinal nativeRetireControl = transitionCount births
  0 removeControlAt : locatedActionOrdinal nativeRemoveControl = S (transitionCount births)
  0 birthStrictlyBeforeRetire : LT (locatedActionOrdinal ownedBirthBeforeControls) (locatedActionOrdinal nativeRetireControl)

||| Locate both checked controls after the actual ordered birth trace.
export
0 locateControlsAfterBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root : name} -> {comp : Component key value world error} ->
  {start, end, mid, last : SystemState name key value world error} ->
  (births : Transitions start end) -> (birth : LocatedActionOccurrence (OInsert root Root comp) births) ->
  (0 retireCheck : checkedApplyAction @{ne} @{ke} (ORetire root) end = Just (ORetireTag, mid)) ->
  (0 removeCheck : checkedApplyAction @{ne} @{ke} (ORemove root) mid = Just (ORemoveTag, last)) ->
  BundleControlLocations name key world error value root births (bundleRootControlTrace ne ke root retireCheck removeCheck) comp
locateControlsAfterBirths {ne} {ke} {root} {end} {mid} {last} births birth retireCheck removeCheck =
  MkBundleControlLocations birth
    (MkLocatedActionOccurrence end mid births retiredEdge (MoreTransitions removedEdge NoTransitions) Refl Refl)
    (MkLocatedActionOccurrence mid last (appendTransitions births (MoreTransitions retiredEdge NoTransitions)) removedEdge NoTransitions Refl
      (appendTransitionsAssociative births (MoreTransitions retiredEdge NoTransitions) (MoreTransitions removedEdge NoTransitions)))
    Refl (trans (releaseAppendCount births (MoreTransitions retiredEdge NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount births) 0)) (cong S (plusZeroRightNeutral (transitionCount births)))))
    (locatedBirthBound birth)
  where
    0 retiredEdge : Transition end mid
    retiredEdge = Fired ne ke (ORetire root) ORetireTag retireCheck
    0 removedEdge : Transition mid last
    removedEdge = Fired ne ke (ORemove root) ORemoveTag removeCheck

||| Native controls do not end the owner's installation. Their evaluator
||| success, not merely their labels, is threaded through the certificate.
export
0 ownControlPairInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, root : name} ->
  {end, mid, last : SystemState name key value world error} ->
  (0 before : installedAt @{ne} actor end = True) ->
  (0 retireCheck : checkedApplyAction @{ne} @{ke} (ORetire root) end = Just (ORetireTag, mid)) ->
  (0 removeCheck : checkedApplyAction @{ne} @{ke} (ORemove root) mid = Just (ORemoveTag, last)) ->
  InstalledTrace name key world error value ne ke actor (bundleRootControlTrace {first = end} {mid} {last} ne ke root retireCheck removeCheck)
ownControlPairInstalled {ne} {ke} {actor} {root} {end} {mid} {last} before retireCheck removeCheck =
  InstalledStep (ORetire root) ORetireTag retireCheck _ before
    (InstalledStep (ORemove root) ORemoveTag removeCheck NoTransitions afterRetire (InstalledEnd afterRemove))
  where
    0 afterRetire : installedAt @{ne} actor mid = True
    afterRetire = installedAfterNonLife ne ke actor (ORetire root) ORetireTag end mid Refl retireCheck before
    0 afterRemove : installedAt @{ne} actor last = True
    afterRemove = installedAfterNonLife ne ke actor (ORemove root) ORemoveTag mid last Refl removeCheck afterRetire

||| A complete, native CP3 block with controls INSIDE its own bundle. It
||| uses old release-core provenance but does not coerce it back to L2R3.
export
0 attachOwnedControlBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, root : name} -> {seedComp, comp : Component key value world error} ->
  {initial, boundary, end, mid, last : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (births : Transitions boundary end) ->
  (ordered : DGamma.L2R3Attached.OrderedForcedRootBundle ne actor (releaseCore episode) [] births) ->
  (0 ownedBirth : BundleOwnedBirth name key world error value ne actor root comp ordered) ->
  (0 installed : InstalledTrace name key world error value ne ke actor births) ->
  (0 retireCheck : checkedApplyAction @{ne} @{ke} (ORetire root) end = Just (ORetireTag, mid)) ->
  (0 removeCheck : checkedApplyAction @{ne} @{ke} (ORemove root) mid = Just (ORemoveTag, last)) ->
  (0 active : supportedActiveAt @{ne} actor last = True) ->
  LocatedOpenEpisodeBlock name key world error value ne ke actor
    (appendTransitions (episodePrefixTrace episode) (appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck)))
attachOwnedControlBody {name} {key} {world} {error} {value} {ne} {ke} {actor} {root} {boundary} {last} episode births ordered ownedBirth installed retireCheck removeCheck active =
  MkLocatedOpenEpisodeBlock (beforeBegin episode) (afterBegin episode) last (priorToBegin episode) (checkedBegin episode)
    (appendTransitions (releaseCore episode) bundle) (appendInstalledTrace (releaseCore episode) bundle (episodeInstalledCore episode) fullInstalled)
    (ActorWithForcedRoots (releaseCore episode) (productionCore (episodeOwnedCore episode)) bundle
      (orderedBundleWithOwnControls ordered ownedBirth retireCheck removeCheck)) NoTransitions
    (noPriorLife episode) NoLifecycleByEnd active split
  where
    0 bundle : Transitions boundary last
    bundle = appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck)
    0 fullInstalled : InstalledTrace name key world error value ne ke actor bundle
    fullInstalled = appendInstalledTrace births (bundleRootControlTrace ne ke root retireCheck removeCheck) installed
      (ownControlPairInstalled (installedAtTraceEnd installed) retireCheck removeCheck)
    0 split : appendTransitions (priorToBegin episode) (MoreTransitions (beginTransition (checkedBegin episode))
      (appendTransitions (appendTransitions (releaseCore episode) bundle) NoTransitions)) = appendTransitions (episodePrefixTrace episode) bundle
    split = trans (episodeAttachSplit episode bundle NoTransitions)
      (cong (appendTransitions (episodePrefixTrace episode)) (appendNoTail bundle))
      where
        0 appendNoTail : {first, end : SystemState name key value world error} -> (run : Transitions first end) -> appendTransitions run NoTransitions = run
        appendNoTail NoTransitions = Refl
        appendNoTail (MoreTransitions edge later) = cong (MoreTransitions edge) (appendNoTail later)

||| Frozen located membership for either control (or any actual member
||| of this append). The offset and upper bound come from the original
||| release cut and the exact native decomposition.
export
0 coverageInOwnedControlBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, root : name} -> {seedComp, comp : Component key value world error} ->
  {initial, boundary, end, mid, last : SystemState name key value world error} -> {label : Action name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (births : Transitions boundary end) ->
  (ordered : DGamma.L2R3Attached.OrderedForcedRootBundle ne actor (releaseCore episode) [] births) ->
  (0 ownedBirth : BundleOwnedBirth name key world error value ne actor root comp ordered) ->
  (0 installed : InstalledTrace name key world error value ne ke actor births) ->
  (0 retireCheck : checkedApplyAction @{ne} @{ke} (ORetire root) end = Just (ORetireTag, mid)) ->
  (0 removeCheck : checkedApplyAction @{ne} @{ke} (ORemove root) mid = Just (ORemoveTag, last)) ->
  (0 active : supportedActiveAt @{ne} actor last = True) ->
  (member : LocatedActionOccurrence label (appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck))) ->
  DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke
    (appendTransitions (episodePrefixTrace episode) (appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck)))
    label (transitionCount (episodePrefixTrace episode) + locatedActionOrdinal member)
coverageInOwnedControlBody {ne} {ke} {actor} {root} {boundary} episode births ordered ownedBirth installed retireCheck removeCheck active member =
  DGamma.CP3.MkAttachedBundleOccurrence actor (attachOwnedControlBody episode births ordered ownedBirth installed retireCheck removeCheck active)
    boundary (releaseCore episode) (productionCore (episodeOwnedCore episode)) _
    (orderedBundleWithOwnControls ordered ownedBirth retireCheck removeCheck) Refl member
    (transitionCount (episodePrefixTrace episode)) (episodePhysicalCut episode) Refl
    (lteAddRight (transitionCount (episodePrefixTrace episode)))
    (replace {p = \n => LTE n (transitionCount (episodePrefixTrace episode) + transitionCount
      (appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck)))}
      (sym (plusSuccRightSucc (transitionCount (episodePrefixTrace episode)) (locatedActionOrdinal member)))
      (plusLteMonotoneLeft (transitionCount (episodePrefixTrace episode)) (S (locatedActionOrdinal member))
        (transitionCount (appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck))) (locatedBirthBound member)))

||| Both CP3 located occurrences, cut plus actual birth-bundle width, and
||| exactly one later. The reason is same-bundle, not a cross-bundle cast.
export
0 coverOwnBundleControls : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, root : name} -> {seedComp, comp : Component key value world error} ->
  {initial, boundary, end, mid, last : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke actor seedComp initial boundary) ->
  (births : Transitions boundary end) ->
  (ordered : DGamma.L2R3Attached.OrderedForcedRootBundle ne actor (releaseCore episode) [] births) ->
  (0 ownedBirth : BundleOwnedBirth name key world error value ne actor root comp ordered) ->
  (0 installed : InstalledTrace name key world error value ne ke actor births) ->
  (0 retireCheck : checkedApplyAction @{ne} @{ke} (ORetire root) end = Just (ORetireTag, mid)) ->
  (0 removeCheck : checkedApplyAction @{ne} @{ke} (ORemove root) mid = Just (ORemoveTag, last)) ->
  (0 active : supportedActiveAt @{ne} actor last = True) ->
  (DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke
    (appendTransitions (episodePrefixTrace episode) (appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck)))
    (ORetire root) (transitionCount (episodePrefixTrace episode) + transitionCount births),
   DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke
    (appendTransitions (episodePrefixTrace episode) (appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck)))
    (ORemove root) (transitionCount (episodePrefixTrace episode) + S (transitionCount births)))
coverOwnBundleControls {name} {key} {world} {error} {value} {ne} {ke} {root} {comp} {initial} {last} episode births ordered ownedBirth installed retireCheck removeCheck active =
  (replace {p = \offset => DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke whole (ORetire root) (cut + offset)}
      (retireControlAt positions) (coverageInOwnedControlBody episode births ordered ownedBirth installed retireCheck removeCheck active
        (nativeRetireControl positions)),
   replace {p = \offset => DGamma.CP3.AttachedBundleOccurrence name key world error value ne ke whole (ORemove root) (cut + offset)}
      (removeControlAt positions) (coverageInOwnedControlBody episode births ordered ownedBirth installed retireCheck removeCheck active
        (nativeRemoveControl positions)))
  where
    0 cut : Nat
    cut = transitionCount (episodePrefixTrace episode)
    0 whole : Transitions initial last
    whole = appendTransitions (episodePrefixTrace episode) (appendTransitions births (bundleRootControlTrace ne ke root retireCheck removeCheck))
    0 positions : BundleControlLocations name key world error value root births (bundleRootControlTrace ne ke root retireCheck removeCheck) comp
    positions = locateControlsAfterBirths births (selectedBirth ownedBirth) retireCheck removeCheck

||| Transport original host activity through the actual foreign root
||| control pair, with no supplied activity of the appended endpoint.
export
0 activeOwnerAfterOwnBundleControls : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor, root : name} ->
  {end, mid, last : SystemState name key value world error} ->
  (0 foreign : Not (actor = root)) ->
  (fiber : Fiber name key value world error) -> (0 found : lookupFiber @{ne} actor (registry end) = Just fiber) ->
  (0 active : isActive (fiberLifecycle fiber) = True) ->
  (0 retireCheck : checkedApplyAction @{ne} @{ke} (ORetire root) end = Just (ORetireTag, mid)) ->
  (0 removeCheck : checkedApplyAction @{ne} @{ke} (ORemove root) mid = Just (ORemoveTag, last)) ->
  supportedActiveAt @{ne} actor last = True
activeOwnerAfterOwnBundleControls {ne} {ke} {actor} {root} {end} {mid} {last} foreign fiber found active retireCheck removeCheck =
  activityFromObservedBinding ne actor last fiber
    (followForeignLabel ne actor fiber (Fired {before = mid} {afterState = last} ne ke (ORemove root) ORemoveTag removeCheck)
      (ORemove root) Refl foreign
      (followForeignLabel ne actor fiber (Fired {before = end} {afterState = mid} ne ke (ORetire root) ORetireTag retireCheck)
        (ORetire root) Refl foreign found)) active
