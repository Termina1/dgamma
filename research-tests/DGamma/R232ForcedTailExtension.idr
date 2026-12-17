module DGamma.R232ForcedTailExtension

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionFrameCore
import DGamma.CP5O19SurfaceSpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| History at the right boundary of the actual forced tape. A control
||| does not introduce a birth or forget the original birth membership.
public export
0 forcedHistoryAtEnd :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {start, coreEnd, before, end : SystemState name key value world error} ->
  {core : Transitions start coreEnd} -> {tape : Transitions before end} ->
  (prior : List name) -> OrderedForcedRootBundle nameEq owner core prior tape -> List name
forcedHistoryAtEnd prior ForcedBundleEnd = prior
forcedHistoryAtEnd prior (ForcedBundleInsert root _ _ _ _ _ next) =
  forcedHistoryAtEnd (root :: prior) next
forcedHistoryAtEnd prior (ForcedBundleRetire _ _ _ _ _ _ _ _ next) =
  forcedHistoryAtEnd prior next
forcedHistoryAtEnd prior (ForcedBundleRemove _ _ _ _ _ _ _ _ next) =
  forcedHistoryAtEnd prior next

||| Extend the actual ordered grammar, at its computed boundary history.
||| The old reasons and control memberships survive constructor by constructor.
public export
0 appendForcedControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {start, coreEnd, before, cut, end : SystemState name key value world error} ->
  {core : Transitions start coreEnd} ->
  {tape : Transitions before cut} -> (controls : Transitions cut end) ->
  (prior : List name) ->
  (old : OrderedForcedRootBundle nameEq owner core prior tape) ->
  OrderedForcedRootBundle nameEq owner core (forcedHistoryAtEnd prior old) controls ->
  OrderedForcedRootBundle nameEq owner core prior (appendTransitions tape controls)
appendForcedControls controls prior ForcedBundleEnd next = next
appendForcedControls controls prior (ForcedBundleInsert root component edge rest inserted reason more) next =
  ForcedBundleInsert root component edge (appendTransitions rest controls) inserted reason
    (appendForcedControls controls (root :: prior) more next)
appendForcedControls controls prior (ForcedBundleRetire root fiber edge rest member found rooted exact more) next =
  ForcedBundleRetire root fiber edge (appendTransitions rest controls) member found rooted exact
    (appendForcedControls controls prior more next)
appendForcedControls controls prior (ForcedBundleRemove root fiber edge rest member found rooted exact more) next =
  ForcedBundleRemove root fiber edge (appendTransitions rest controls) member found rooted exact
    (appendForcedControls controls prior more next)

||| Get installedness at the *current* nominated body end from its tape.
export
0 installedAtTraceEnd :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  InstalledTrace name key world error value nameEq keyEq owner tape ->
  installedAt @{nameEq} owner end = True
installedAtTraceEnd (InstalledEnd final) = final
installedAtTraceEnd (InstalledStep _ _ _ _ _ next) = installedAtTraceEnd next

||| A real retire retains the selected foreign owner's installation AND
||| leaves the controlled declaration present as the very retired fiber.
export
0 retireKeepsOwnerAndRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, root : name) ->
  Not (owner = root) -> (before, middle : SystemState name key value world error) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} root (registry before) = Just fiber ->
  installedAt @{nameEq} owner before = True -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} (ORetire root) before = Just (tag, middle) ->
  (installedAt @{nameEq} owner middle = True,
   lookupFiber @{nameEq} root (registry middle) = Just (retireFiber fiber))
retireKeepsOwnerAndRoot nameEq keyEq owner root distinct (MkSystemState ambient source) middle fiber known present tag checked =
  (trans (sym (foreignInstalledStable nameEq keyEq owner (ORetire root) distinct
    (MkSystemState ambient source) middle tag raw)) present,
   consume (retireSuccessView nameEq keyEq root ambient source tag middle raw))
  where
    0 raw : applyAction @{nameEq} @{keyEq} (ORetire root) (MkSystemState ambient source) = Just (tag, middle)
    raw = checkedActionProjects nameEq keyEq (ORetire root) (MkSystemState ambient source) middle tag checked

    0 consume : {controlTag : RuleTag} -> {stopped : SystemState name key value world error} ->
      RetireSuccessView name key world error value nameEq root ambient source controlTag stopped ->
      lookupFiber @{nameEq} root (registry stopped) = Just (retireFiber fiber)
    consume (MkRetireSuccessView old found) =
      trans (lookupReplacedFiber @{nameEq} root old (retireFiber old) source found)
        (cong (\f => Just (retireFiber f)) (justInjective (trans (sym found) known)))

||| Remove has a different native endpoint: only it clears the controlled
||| binding. The same owner is still installed across this foreign action.
export
0 removeKeepsOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, root : name) ->
  Not (owner = root) -> (before, finish : SystemState name key value world error) ->
  installedAt @{nameEq} owner before = True -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} (ORemove root) before = Just (tag, finish) ->
  (installedAt @{nameEq} owner finish = True,
   lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (registry finish) = Nothing)
removeKeepsOwner {name} {key} {world} {error} {value}
  nameEq keyEq owner root distinct (MkSystemState ambient source) finish present tag checked =
  (trans (sym (foreignInstalledStable nameEq keyEq owner (ORemove root) distinct
    (MkSystemState ambient source) finish tag raw)) present,
   consume (removeSuccessView nameEq keyEq root ambient source tag finish raw))
  where
    0 raw : applyAction @{nameEq} @{keyEq} (ORemove root) (MkSystemState ambient source) = Just (tag, finish)
    raw = checkedActionProjects nameEq keyEq (ORemove root) (MkSystemState ambient source) finish tag checked

    0 missing : (entries : List (Binding name (\_ => Fiber name key value world error))) ->
      Not (Elem root (bindingKeys entries)) -> lookupEntries @{nameEq} root entries = Nothing
    missing [] absent = Refl
    missing (Bind current fiber :: rest) absent =
      observe (decEq @{nameEq} root current) Refl
      where
        0 observe : (result : Dec (root = current)) ->
          decEq @{nameEq} root current = result -> lookupEntries @{nameEq} root (Bind current fiber :: rest) = Nothing
        observe (Yes same) exact = case same of Refl => void (absent Here)
        observe (No different) exact = rewrite exact in missing rest (\later => absent (There later))

    0 deletion : (entries : Registry name key value world error) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (deleteBinding @{nameEq} root entries) = Nothing
    deletion (MkCoeffectContext entries distinctKeys) =
      missing (deleteEntries @{nameEq} root entries) (deletedKeyNotElem @{nameEq} root entries distinctKeys)

    0 consume : {controlTag : RuleTag} -> {stopped : SystemState name key value world error} ->
      RemoveSuccessView name key world error value nameEq root ambient source controlTag stopped ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (registry stopped) = Nothing
    consume (MkRemoveSuccessView _ _ _ _) = deletion source

||| Change only the nominated right boundary. The promoted prefix has to be
||| a prefix of THIS suffix, not a separately executed control word.
public export
0 rebuildLocatedWithControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final, newEnd : SystemState name key value world error} ->
  {global : Transitions initial final} ->
  (old : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner global) ->
  (added : Transitions (blockEnd old) newEnd) -> (rest : Transitions newEnd final) ->
  appendTransitions added rest = traceAfterBlock old ->
  InstalledTrace name key world error value nameEq keyEq owner added ->
  ActorLifecycleOnly nameEq owner (appendTransitions (blockBody old) added) ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner global
rebuildLocatedWithControls {name} {key} {world} {error} {value} {nameEq} {keyEq}
  {owner} {initial} {final} {newEnd} old added rest split installed grammar =
  MkLocatedOpenEpisodeBlock (blockPreStart old) (blockStart old) newEnd
    (traceBeforeBlock old) (blockOpening old) (appendTransitions (blockBody old) added)
    (appendInstalledTrace (blockBody old) added (blockBodyInstalled old) installed) grammar
    rest (noEarlierLifecycle old)
    (dropOutside added rest (replace {p = NoLifecycleBy owner} (sym split) (noLaterLifecycle old)))
    (blockActiveAtFinal old)
    (trans (cong (\remaining => appendTransitions (traceBeforeBlock old)
         (MoreTransitions (beginTransition (blockOpening old)) remaining))
       (trans (appendTransitionsAssociative (blockBody old) added rest)
              (cong (appendTransitions (blockBody old)) split))) (blockDecomposition old))
  where
    0 dropOutside : {from, thru, to : SystemState name key value world error} ->
      (promoted : Transitions from thru) -> (suffix : Transitions thru to) ->
      NoLifecycleBy owner (appendTransitions promoted suffix) -> NoLifecycleBy owner suffix
    dropOutside NoTransitions suffix outside = outside
    dropOutside (MoreTransitions step later) suffix (NoLifecycleByStep _ _ _ outside) =
      dropOutside later suffix outside

||| Promote a locally bundled, still-present root's consecutive controls
||| from the very suffix of a located block. Use this at the rightmost
||| selected block, or separately prove that there is no overlap with a later
||| selection. No reached run, replacement block or repaired grammar is input.
public export
0 growLocatedThroughDisposal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, root : name) ->
  Not (owner = root) ->
  {initial, final, middle, end, coreEnd : SystemState name key value world error} ->
  {global : Transitions initial final} ->
  (old : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner global) ->
  (core : Transitions (blockStart old) coreEnd) -> ActorLifecycleCore nameEq owner core ->
  (tape : Transitions coreEnd (blockEnd old)) ->
  (grammar : OrderedForcedRootBundle nameEq owner core [] tape) ->
  blockBody old = appendTransitions core tape ->
  Elem root (forcedHistoryAtEnd [] grammar) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} root (registry (blockEnd old)) = Just fiber ->
  fiberParent fiber = Root ->
  (retireTag, removeTag : RuleTag) ->
  (retireChecked : checkedApplyAction @{nameEq} @{keyEq} (ORetire root) (blockEnd old) = Just (retireTag, middle)) ->
  (removeChecked : checkedApplyAction @{nameEq} @{keyEq} (ORemove root) middle = Just (removeTag, end)) ->
  (rest : Transitions end final) ->
  MoreTransitions (Fired nameEq keyEq (ORetire root) retireTag retireChecked)
    (MoreTransitions (Fired nameEq keyEq (ORemove root) removeTag removeChecked) rest) = traceAfterBlock old ->
  (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner global,
   lookupFiber @{nameEq} root (registry middle) = Just (retireFiber fiber),
   lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (registry end) = Nothing)
growLocatedThroughDisposal {name} {key} {world} {error} {value} nameEq keyEq owner root distinct
  {final} {middle} {end} old core coreGrammar tape grammar oldBody member fiber found rooted
  retireTag removeTag retireChecked removeChecked rest split =
  (rebuildLocatedWithControls old added rest split
    (InstalledStep (ORetire root) retireTag retireChecked (MoreTransitions removeEdge NoTransitions) installedBefore
      (InstalledStep (ORemove root) removeTag removeChecked NoTransitions (fst retirement) (InstalledEnd (fst removal))))
    expanded,
   snd retirement, snd removal)
  where
    retireEdge : Transition (blockEnd old) middle
    retireEdge = Fired nameEq keyEq (ORetire root) retireTag retireChecked

    removeEdge : Transition middle end
    removeEdge = Fired nameEq keyEq (ORemove root) removeTag removeChecked

    added : Transitions (blockEnd old) end
    added = MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions)

    0 installedBefore : installedAt @{nameEq} owner (blockEnd old) = True
    installedBefore = installedAtTraceEnd (blockBodyInstalled old)

    0 retirement : (installedAt @{nameEq} owner middle = True,
      lookupFiber @{nameEq} root (registry middle) = Just (retireFiber fiber))
    retirement = retireKeepsOwnerAndRoot nameEq keyEq owner root distinct (blockEnd old) middle
      fiber found installedBefore retireTag retireChecked

    0 removal : (installedAt @{nameEq} owner end = True,
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (registry end) = Nothing)
    removal = removeKeepsOwner nameEq keyEq owner root distinct middle end (fst retirement) removeTag removeChecked

    0 attached : OrderedForcedRootBundle nameEq owner core (forcedHistoryAtEnd [] grammar) added
    attached = ForcedBundleRetire root fiber retireEdge (MoreTransitions removeEdge NoTransitions)
      member found rooted Refl
      (ForcedBundleRemove root (retireFiber fiber) removeEdge NoTransitions member (snd retirement)
        (trans (fiberParentRetireHint fiber) rooted) Refl ForcedBundleEnd)

    0 expanded : ActorLifecycleOnly nameEq owner (appendTransitions (blockBody old) added)
    expanded = replace {p = ActorLifecycleOnly nameEq owner}
      (trans (sym (appendTransitionsAssociative core tape added))
             (cong (\body => appendTransitions body added) (sym oldBody)))
      (ActorWithForcedRoots core coreGrammar (appendTransitions tape added)
        (appendForcedControls added [] grammar attached))

||| Orchestration controls cannot add a generated actor birth. Preserve
||| the exact safety exclusion when promoting those two native edges.
export
0 noChildThroughControls :
  {name, key, world, error : Type} -> {value : key -> Type} -> {forbidden, root : name} ->
  {start, cut, middle, finish : SystemState name key value world error} ->
  (body : Transitions start cut) -> NoGeneratedChild forbidden body ->
  (retiring : Transition cut middle) -> transitionAction retiring = ORetire root ->
  (removing : Transition middle finish) -> transitionAction removing = ORemove root ->
  NoGeneratedChild forbidden (appendTransitions body (MoreTransitions retiring (MoreTransitions removing NoTransitions)))
noChildThroughControls _ NoGeneratedChildEnd retiring retiredLabel removing removedLabel =
  NoGeneratedChildStep retiring _ (\parent, component, candidate =>
    case trans (sym retiredLabel) candidate of Refl impossible)
    (NoGeneratedChildStep removing _ (\parent, component, candidate =>
      case trans (sym removedLabel) candidate of Refl impossible) NoGeneratedChildEnd)
noChildThroughControls _ (NoGeneratedChildStep edge rest exclude tail) retiring retiredLabel removing removedLabel =
  NoGeneratedChildStep edge _ exclude (noChildThroughControls rest tail retiring retiredLabel removing removedLabel)
