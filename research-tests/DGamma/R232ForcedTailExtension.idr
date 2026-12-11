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
