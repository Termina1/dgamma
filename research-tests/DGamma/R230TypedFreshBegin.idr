module DGamma.R230TypedFreshBegin

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedFirstSource
import DGamma.R228RootRemoveAlgebra
import DGamma.R230SerialRootBegin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact typed fresh source.
export
0 beginBeforeTypedFreshRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor : name) ->
  Not (actor = root) -> (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {first, next, originalEnd : SystemState name key value world error} ->
  (coreHead : Transition first next) -> (coreTail : Transitions next (MkSystemState ambient source)) ->
  (coreAligned : AlignedTransitions name key world error value nameEq keyEq (MoreTransitions coreHead coreTail)) ->
  (absent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing) ->
  (guard : provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq}
    (componentProvisions component) (bindings source) = True) ->
  (rootChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (OInsert root Root component) (MkSystemState ambient source) = Just (OInsertTag,
      MkSystemState ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent))) ->
  (opening : BeginStep nameEq keyEq actor
    (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)) originalEnd) ->
  SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source
    (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)) originalEnd
    (Fired nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) opening
beginBeforeTypedFreshRoot {name} {key} {world} {error} {value} nameEq keyEq root actor distinct component ambient source
  {originalEnd} coreHead coreTail coreAligned absent guard rootChecked opening =
  case o20ObserveActualBegin nameEq keyEq actor
    (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)) originalEnd opening of
    MkO20BeginObservation reader parent table snapshot owner resolved onset =>
      replay reader parent table snapshot owner resolved onset
        (trans (sym (lookupInsertOther @{nameEq} actor root distinct (freshFiber component Root) source absent)) owner)
        (trans (sym (resolveViewInactiveInsert nameEq keyEq (dependencies (componentDependencies reader)) root component Root source absent)) resolved)
        (resolveCommittedValuesInactiveInsert nameEq keyEq (dependencies (componentDependencies reader))
          snapshot root component Root source absent)
  where
    0 relicense : (at : Registry name key value world error) ->
      (absent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root at = Nothing) ->
      provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq}
        (componentProvisions component) (bindings at) = True ->
      registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (MkSystemState ambient at) = True ->
      CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState ambient at) (OInsert root Root component) OInsertTag
    relicense at absent guarded wf =
      case DGamma.CP4DeletionSelectedForeignOrchestration.setFreshFromAbsent nameEq root (freshFiber component Root) at absent of
        (applied ** succeeded) => MkCheckedEarlyApplication (MkSystemState ambient (coeffectAfter applied))
          (checkRawAtExactEndpoint nameEq keyEq (OInsert root Root component) OInsertTag (MkSystemState ambient at) (MkSystemState ambient (coeffectAfter applied)) wf
            (rewrite guarded in rewrite succeeded in Refl))
    0 replay : (reader : Component key value world error) -> (parent : Parent name) ->
      (table : OwnedTable key value (componentProvisions reader)) ->
      (snapshot : View name (dependencies (componentDependencies reader))) ->
      (owner : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (insertBinding @{nameEq} root (freshFiber component Root) source absent) =
        Just (MkFiber reader parent False table (Inactive Nothing))) ->
      (resolved : resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies reader)) (insertBinding @{nameEq} root (freshFiber component Root) source absent) = Just snapshot) ->
      (onset : MkSystemState ambient (replaceBinding @{nameEq} actor
        (MkFiber reader parent False table (Reloading (componentProgram reader) id snapshot)) (insertBinding @{nameEq} root (freshFiber component Root) source absent)) = originalEnd) ->
      (earlyOwner : lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source =
        Just (MkFiber reader parent False table (Inactive Nothing))) ->
      (earlyResolved : resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies reader)) source = Just snapshot) ->
      (resolveSame : resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (dependencies (componentDependencies reader)) snapshot (insertBinding @{nameEq} root (freshFiber component Root) source absent) =
          resolveCommittedValues {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
            (dependencies (componentDependencies reader)) snapshot source) ->
      SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source
        (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)) originalEnd (Fired nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) opening
    replay reader parent table snapshot owner resolved onset earlyOwner earlyResolved resolveSame =
      MkSerialRootBeginCrossing absent guard reader parent table snapshot earlyOwner owner earlyResolved resolved resolveSame onset
        (MkBeginStep checkedEarly)
        (relicense
          (replaceBinding @{nameEq} actor (MkFiber reader parent False table (Reloading (componentProgram reader) id snapshot)) source)
          (trans (lookupReplaceOther @{nameEq} root actor (\same => distinct (sym same))
            (MkFiber reader parent False table (Reloading (componentProgram reader) id snapshot)) source) absent)
          (beginRootGuardAfterSnapshot nameEq keyEq (componentProvisions component) actor
            (MkFiber reader parent False table (Inactive Nothing))
            (MkFiber reader parent False table (Reloading (componentProgram reader) id snapshot)) source earlyOwner Refl guard)
          (checkedActionTargetValid nameEq keyEq (LBegin actor) (MkSystemState ambient source) _ LBeginTag checkedEarly))
      where
        0 checkedEarly : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
          (LBegin actor) (MkSystemState ambient source) = Just (LBeginTag,
            MkSystemState ambient (replaceBinding @{nameEq} actor
              (MkFiber reader parent False table (Reloading (componentProgram reader) id snapshot)) source))
        checkedEarly = checkRawAtExactEndpoint nameEq keyEq (LBegin actor) LBeginTag (MkSystemState ambient source)
          (MkSystemState ambient (replaceBinding @{nameEq} actor
            (MkFiber reader parent False table (Reloading (componentProgram reader) id snapshot)) source))
          (nonemptyAlignedCutValid nameEq keyEq coreHead coreTail coreAligned)
          (beginRawFromSnapshot nameEq keyEq actor ambient source reader parent table snapshot earlyOwner earlyResolved)

||| Genuinely attached singleton from the original core. Its old checker
||| supplies the original root declaration guard; the returned Begin and
||| later root are independently licensed on the earlier branch.
export
0 typedSingletonForcedRootAcrossBegin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  Not (actor = owner) -> Not (actor = root) -> (component : Component key value world error) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  {first, next, originalEnd : SystemState name key value world error} ->
  (coreHead : Transition first next) -> (coreTail : Transitions next (MkSystemState ambient source)) ->
  (coreAligned : AlignedTransitions name key world error value nameEq keyEq (MoreTransitions coreHead coreTail)) ->
  (absent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing) ->
  (rootChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (OInsert root Root component) (MkSystemState ambient source) = Just (OInsertTag,
      MkSystemState ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent))) ->
  OrderedForcedRootBundle nameEq owner (MoreTransitions coreHead coreTail) []
    (MoreTransitions (Fired {before = MkSystemState {name} {key} {value} {world} {error} ambient source}
      {afterState = MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)} nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) NoTransitions) ->
  (opening : BeginStep nameEq keyEq actor
    (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)) originalEnd) ->
  (AttachedRelease name key world error value nameEq owner (MoreTransitions coreHead coreTail) component,
   SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source
    (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)) originalEnd
    (Fired {before = MkSystemState {name} {key} {value} {world} {error} ambient source}
      {afterState = MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)} nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) opening)
typedSingletonForcedRootAcrossBegin {name} {key} {world} {error} {value} nameEq keyEq owner actor root foreignOwner distinct component ambient source
  coreHead coreTail coreAligned absent rootChecked forced opening =
  (released forced,
   beginBeforeTypedFreshRoot nameEq keyEq root actor distinct component ambient source
     coreHead coreTail coreAligned absent
     (fst (snd (sourceRootPlan nameEq keyEq root component ambient source
       (Fired {before = MkSystemState {name} {key} {value} {world} {error} ambient source}
      {afterState = MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)} nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) NoTransitions
       (AlignedStep (OInsert root Root component) OInsertTag rootChecked NoTransitions AlignedEnd) Refl)))
     rootChecked opening)
  where
    0 released : OrderedForcedRootBundle nameEq owner (MoreTransitions coreHead coreTail) []
      (MoreTransitions (Fired {before = MkSystemState {name} {key} {value} {world} {error} ambient source}
      {afterState = MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)} nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) NoTransitions) ->
      AttachedRelease name key world error value nameEq owner (MoreTransitions coreHead coreTail) component
    released (ForcedBundleInsert selected payload _ _ label reason _) =
      case label of Refl => firstReasonReleased reason
    released (ForcedBundleRetire _ _ _ _ prior _ _ _ _) = void (uninhabited prior)
    released (ForcedBundleRemove _ _ _ _ prior _ _ _ _) = void (uninhabited prior)
