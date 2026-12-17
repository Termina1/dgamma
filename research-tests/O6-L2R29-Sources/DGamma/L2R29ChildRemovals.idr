module DGamma.L2R29ChildRemovals

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionPlanSuccess
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R10PhaseScan
import DGamma.L2R29ChildSquare
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful raw removal from the exact observed binding and all three
||| operational guards of ORemove. Reliance is a separate LUnload check;
||| this lemma never infers it from the absence of child pointers.
export
0 removeAtPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (ambient : world) ->
  (source : Registry name key value world error) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} actor source = Just fiber) ->
  (0 allowed : retired fiber && isInactive (fiberLifecycle fiber) && not (hasChild {name} {key} {world} {error} {value} @{ne} actor source) = True) ->
  applyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove actor) (MkSystemState ambient source) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} actor source))
removeAtPresent ne ke actor ambient source fiber found allowed = rewrite found in rewrite allowed in Refl

||| Change only the childlessness conjunct from one checked deletion cut
||| to another. The precise retired/inactive fiber has not changed.
export
0 removalGuardWithChildlessness : {name, key, world, error : Type} -> {value : key -> Type} ->
  (fiber : Fiber name key value world error) -> (old, next : Bool) ->
  (0 oldEmpty : old = False) -> (0 nextEmpty : next = False) ->
  (0 allowed : retired fiber && isInactive (fiberLifecycle fiber) && not old = True) ->
  retired fiber && isInactive (fiberLifecycle fiber) && not next = True
removalGuardWithChildlessness fiber old next oldEmpty nextEmpty allowed =
  replace {p = \bit => retired fiber && isInactive (fiberLifecycle fiber) && not bit = True}
    (trans oldEmpty (sym nextEmpty)) allowed

||| Commute two checked removals of distinct children of one actual owner.
||| The only extra operational premise is childlessness of B at the common
||| source (not inferred from a cut after A disappeared). The old B edge
||| supplies its retired/inactive binding; A's original guard is transported
||| through actual deletion of B. No alternate check or endpoint is assumed.
export
0 transposeRemoveSiblings : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, a, b : name) ->
  (0 distinct : Not (b = a)) -> (ambient : world) -> (source : Registry name key value world error) ->
  {middle, final : SystemState name key value world error} -> {tagA, tagB : RuleTag} ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (0 aChild : phaseActionOwner {name} {key} {world} {error} {value} ne (MkSystemState ambient source) (ORemove a) = Just owner) ->
  (0 bChild : phaseActionOwner {name} {key} {world} {error} {value} ne (MkSystemState ambient source) (ORemove b) = Just owner) ->
  (0 bInitiallyLeaf : hasChild {name} {key} {world} {error} {value} @{ne} b source = False) ->
  (0 removeA : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove a) (MkSystemState ambient source) = Just (tagA, middle)) ->
  (0 removeB : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove b) middle = Just (tagB, final)) ->
  InternalControlSquare name key world error value ne (ORemove a) (ORemove b)
    {source = MkSystemState ambient source} {originalEnd = final}
    (MoreTransitions (Fired {before = MkSystemState ambient source} {afterState = middle} ne ke (ORemove a) tagA removeA)
      (MoreTransitions (Fired {before = middle} {afterState = final} ne ke (ORemove b) tagB removeB) NoTransitions))
transposeRemoveSiblings {name} {key} {world} {error} {value}
  ne ke owner a b distinct ambient source {middle} {final} {tagA} {tagB} valid aChild bChild bInitiallyLeaf removeA removeB =
  case removeSuccessView ne ke a ambient source tagA middle
    (checkedActionProjects ne ke (ORemove a) (MkSystemState ambient source) middle tagA removeA) of
    MkRemoveSuccessView aFiber aFound aRemovable aNoChild =>
      case removeSuccessView ne ke b ambient (deleteBinding @{ne} a source) tagB final
        (checkedActionProjects ne ke (ORemove b) (MkSystemState ambient (deleteBinding @{ne} a source)) final tagB removeB) of
        MkRemoveSuccessView bFiber bAfterDelete bRemovable bNoChild =>
          construct aFiber bFiber aFound aRemovable aNoChild bAfterDelete bRemovable bNoChild removeA removeB
  where
    firstState : SystemState name key value world error
    firstState = MkSystemState ambient source
    originalMiddle : SystemState name key value world error
    originalMiddle = MkSystemState ambient (deleteBinding @{ne} a source)
    originalEnd : SystemState name key value world error
    originalEnd = MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source))
    altMiddle : SystemState name key value world error
    altMiddle = MkSystemState ambient (deleteBinding @{ne} b source)
    altEnd : SystemState name key value world error
    altEnd = MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b source))
    0 construct : (aFiber, bFiber : Fiber name key value world error) ->
      (0 aFound : lookupFiber {name} {key} {world} {error} {value} @{ne} a source = Just aFiber) ->
      (0 aRemovable : retired aFiber && isInactive (fiberLifecycle aFiber) && not (hasChild {name} {key} {world} {error} {value} @{ne} a source) = True) ->
      (0 aNoChild : hasChild {name} {key} {world} {error} {value} @{ne} a source = False) ->
      (0 bAfterDelete : lookupFiber {name} {key} {world} {error} {value} @{ne} b (registry originalMiddle) = Just bFiber) ->
      (0 bRemovable : retired bFiber && isInactive (fiberLifecycle bFiber) && not (hasChild {name} {key} {world} {error} {value} @{ne} b (registry originalMiddle)) = True) ->
      (0 bNoChild : hasChild {name} {key} {world} {error} {value} @{ne} b (registry originalMiddle) = False) ->
      (0 remA : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove a) (MkSystemState ambient source) = Just (ORemoveTag, originalMiddle)) ->
      (0 remB : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove b) originalMiddle = Just (ORemoveTag, originalEnd)) ->
      InternalControlSquare name key world error value ne (ORemove a) (ORemove b)
        {source = MkSystemState ambient source} {originalEnd}
        (MoreTransitions (Fired {before = MkSystemState ambient source} {afterState = originalMiddle} ne ke (ORemove a) ORemoveTag remA)
          (MoreTransitions (Fired {before = originalMiddle} {afterState = originalEnd} ne ke (ORemove b) ORemoveTag remB) NoTransitions))
    construct aFiber bFiber aFound aRemovable aNoChild bAfterDelete bRemovable bNoChild remA remB =
      MkInternalControlSquare altMiddle altEnd early later Refl Refl
        (internalPairsExternal ne owner oldFirst oldSecond early later aChild originalBOwner bChild movedAOwner)
        observation (snapshotIntoExtensional ne originalEnd altEnd observation)
      where
        0 observation : runtimeSnapshot originalEnd = runtimeSnapshot altEnd
        observation = cong (MkRuntimeSnapshot ambient) (deleteBindingDistinctCommuteBindings ne b a distinct source)
        0 bAtSource : lookupFiber {name} {key} {world} {error} {value} @{ne} b source = Just bFiber
        bAtSource = trans (sym (lookupDeleteOther @{ne} b a distinct source)) bAfterDelete
        0 aAfterDelete : lookupFiber {name} {key} {world} {error} {value} @{ne} a (registry altMiddle) = Just aFiber
        aAfterDelete = trans (lookupDeleteOther @{ne} a b (\eq => distinct (sym eq)) source) aFound
        0 aStillLeaf : hasChild {name} {key} {world} {error} {value} @{ne} a (registry altMiddle) = False
        aStillLeaf = hasChildDeleteFalse ne a b source aNoChild
        oldFirst : Transition firstState originalMiddle
        oldFirst = Fired ne ke (ORemove a) ORemoveTag remA
        oldSecond : Transition originalMiddle originalEnd
        oldSecond = Fired ne ke (ORemove b) ORemoveTag remB
        0 earlyCheck : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove b) (MkSystemState ambient source) = Just (ORemoveTag, altMiddle)
        earlyCheck = checkedFromRaw ne ke (ORemove b) (MkSystemState ambient source) altMiddle ORemoveTag valid
          (removeAtPresent ne ke b ambient source bFiber bAtSource
            (removalGuardWithChildlessness bFiber _ _ bNoChild bInitiallyLeaf bRemovable))
        early : Transition firstState altMiddle
        early = Fired ne ke (ORemove b) ORemoveTag earlyCheck
        later : Transition altMiddle altEnd
        later = Fired ne ke (ORemove a) ORemoveTag
          (checkedFromRaw ne ke (ORemove a) altMiddle altEnd ORemoveTag
            (checkedActionTargetValid ne ke (ORemove b) (MkSystemState ambient source) altMiddle ORemoveTag earlyCheck)
            (removeAtPresent ne ke a ambient (registry altMiddle) aFiber aAfterDelete
              (removalGuardWithChildlessness aFiber _ _ aNoChild aStillLeaf aRemovable)))
        0 originalBOwner : phaseActionOwner {name} {key} {world} {error} {value} ne originalMiddle (ORemove b) = Just owner
        originalBOwner = trans (controlOwnerAtLookup ne originalMiddle b bFiber bAfterDelete)
          (trans (sym (controlOwnerAtLookup ne (MkSystemState ambient source) b bFiber bAtSource)) bChild)
        0 movedAOwner : phaseActionOwner {name} {key} {world} {error} {value} ne altMiddle (ORemove a) = Just owner
        movedAOwner = trans (controlOwnerAtLookup ne altMiddle a aFiber aAfterDelete)
          (trans (sym (controlOwnerAtLookup ne (MkSystemState ambient source) a aFiber aFound)) aChild)
