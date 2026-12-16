module DGamma.L2R20RetireSquare

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5L2R1ChildRelocation
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R2RetireInsert
import DGamma.L2R4InsertReplay
import DGamma.L2R5Extensional
import DGamma.L2R11ClassifierSquare
import Decidable.Equality

%default total
%unbound_implicits off


||| Reverse the native Retire effects on name freshness and declaration
||| disjointness. Derive a checked early Root insertion from the historical
||| checked pair; its applicability is not a predicate assumed of the target.
export
0 checkedRootBeforeRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, child : name) ->
  (component : Component key value world error) ->
  (source, retired, oldEnd : SystemState name key value world error) ->
  (0 different : Not (child = root)) ->
  (0 valid : registryWellFormed @{nameEq} @{keyEq} source = True) ->
  (0 oldRetire : checkedApplyAction @{nameEq} @{keyEq} (ORetire child) source = Just (ORetireTag, retired)) ->
  (0 oldRoot : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) retired = Just (OInsertTag, oldEnd)) ->
  (early : SystemState name key value world error **
    checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) source = Just (OInsertTag, early))
checkedRootBeforeRetire {name} {key} {world} {error} {value} nameEq keyEq root child component
  (MkSystemState ambient fibers) retired oldEnd different valid oldRetire oldRoot =
  case retireSuccessView nameEq keyEq child ambient fibers ORetireTag retired
    (checkedActionProjects nameEq keyEq (ORetire child) (MkSystemState ambient fibers) retired ORetireTag oldRetire) of
    MkRetireSuccessView old found =>
      case foreignInsertPlanView nameEq keyEq root Root component ambient
        (replaceBinding @{nameEq} child (retireFiber old) fibers) OInsertTag oldEnd
        (checkedActionProjects nameEq keyEq (OInsert root Root component)
          (MkSystemState ambient (replaceBinding @{nameEq} child (retireFiber old) fibers)) oldEnd OInsertTag oldRoot) of
        MkForeignInsertPlanView absent free =>
          case checkedRootInsert nameEq keyEq root component ambient fibers
            (trans (sym (lookupReplaceOther @{nameEq} root child (\same => different (sym same)) (retireFiber old) fibers)) absent)
            (trans (sym (provisionsDisjointRetireEntries nameEq keyEq (componentProvisions component)
              (bindings fibers) child old (lookupFiberEntries nameEq child old fibers found)))
              (trans (cong (provisionsDisjointFrom {name} {key} {world} {error} {value} @{keyEq} (componentProvisions component))
                (sym (replaceBindingRuntimeBindings nameEq child (retireFiber old) fibers))) free)) valid of
            MkCheckedSnapshotStep early checked _ => (early ** checked)

||| Admitted source-native retirement: the actual lookup is of an installed
||| child of the specified foreign actor. Distinct name guards are explicit.
public export
record ForeignRetire (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (root, owner : name)
  (source, target : SystemState name key value world error) where
  constructor MkForeignRetire
  retiredChild : name
  retiredPayload : Fiber name key value world error
  0 retireFound : lookupFiber @{nameEq} retiredChild (registry source) = Just retiredPayload
  0 retireParent : fiberParent retiredPayload = ChildOf owner
  0 retireForeign : Not (owner = root)
  0 retireDifferent : Not (retiredChild = root)
  0 retireSourceValid : registryWellFormed @{nameEq} @{keyEq} source = True
  0 retireChecked : checkedApplyAction @{nameEq} @{keyEq} (ORetire retiredChild) source = Just (ORetireTag, target)

||| A root pulled before the selected verified child control. The produced
||| late edge has the SAME actual child and role, including source lookup.
public export
record RootRetireSwap (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (root, owner : name)
  (component : Component key value world error)
  {source, middle, oldEnd : SystemState name key value world error}
  (0 original : ForeignRetire name key world error value nameEq keyEq root owner source middle) where
  constructor MkRootRetireSwap
  earlyRootState : SystemState name key value world error
  swappedLocalEnd : SystemState name key value world error
  0 swappedRootCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) source = Just (OInsertTag, earlyRootState)
  swappedRetire : ForeignRetire name key world error value nameEq keyEq root owner earlyRootState swappedLocalEnd
  0 swappedChildExact : retiredChild swappedRetire = retiredChild original
  0 swappedLocalEndpoint : RegistryExtensional name key world error value nameEq oldEnd swappedLocalEnd

||| Consume the original native pair to produce both checked alternate
||| edges, rederive the late child lookup, and retain the actual endpoint.
export
0 swapForeignRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  (component : Component key value world error) ->
  {source, middle, oldEnd : SystemState name key value world error} ->
  (original : ForeignRetire name key world error value nameEq keyEq root owner source middle) ->
  (0 oldRoot : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) middle = Just (OInsertTag, oldEnd)) ->
  RootRetireSwap name key world error value nameEq keyEq root owner component {oldEnd = oldEnd} original
swapForeignRetire nameEq keyEq root owner component {source} {middle} {oldEnd} original oldRoot =
  case checkedRootBeforeRetire nameEq keyEq root (retiredChild original) component source middle oldEnd
    (retireDifferent original) (retireSourceValid original) (retireChecked original) oldRoot of
    (early ** earlyCheck) =>
      case produceRetireClassifierSquare nameEq keyEq (retiredChild original) owner root (retiredPayload original)
        component source middle oldEnd early (retireFound original) (retireParent original)
        (retireForeign original) (retireDifferent original) (retireSourceValid original) (retireChecked original) oldRoot earlyCheck of
        MkClassifierSquare earlyState end earlyOk lateOk admitted free same =>
          MkRootRetireSwap earlyState end earlyOk
            (MkForeignRetire (retiredChild original) (retiredPayload original)
              (trans (childForeignLookupFrame nameEq keyEq (retiredChild original)
                (OInsert root Root component) OInsertTag earlyOk (retireDifferent original)) (retireFound original))
              (retireParent original) (retireForeign original) (retireDifferent original)
              (checkedActionTargetValid nameEq keyEq (OInsert root Root component) source earlyState OInsertTag earlyOk) lateOk)
            Refl same

||| Reify the retire proof as a native transition with its original label,
||| tag, source/target indices and exact dictionaries.
public export
foreignRetireEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {source, end : SystemState name key value world error} ->
  ForeignRetire name key world error value nameEq keyEq root owner source end -> Transition source end
foreignRetireEdge {nameEq} {keyEq} step = Fired nameEq keyEq (ORetire (retiredChild step)) ORetireTag (retireChecked step)
