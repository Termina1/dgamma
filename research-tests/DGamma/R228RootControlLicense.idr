module DGamma.R228RootControlLicense

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionCommuteCore
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Retirement changes existing control, not the declared provision scan.
public export
0 retireRootGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (request : CoeffectSpec key) ->
  (actor : name) -> (old : Fiber name key value world error) ->
  (source : Registry name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor source = Just old ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request
    (bindings (replaceBinding @{nameEq} {value = FiberAt name key value world error} actor (retireFiber old) source)) =
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request (bindings source)
retireRootGuard {name} {key} {world} {error} {value} nameEq keyEq request actor old
  (MkCoeffectContext entries unique) found =
    provisionsDisjointRetireEntries {name} {key} {world} {error} {value} nameEq keyEq request entries actor old found

||| Removing the actual row cannot create an overlapping provider.
public export
0 removeRootGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (request : CoeffectSpec key) ->
  (actor : name) -> (source : Registry name key value world error) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request (bindings source) = True ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request
    (bindings (deleteBinding @{nameEq} {value = FiberAt name key value world error} actor source)) = True
removeRootGuard {name} {key} {world} {error} {value} nameEq keyEq request actor source guarded =
  replace {p = \entries => provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request entries = True}
    (sym (deleteBindingRuntimeBindings nameEq actor source))
    (provisionsDisjointDelete {name} {key} {world} {error} {value} nameEq keyEq request (bindings source) actor guarded)

||| Project the exact native Retire and derive the next root's licenses.
public export
0 retireRootCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (request : CoeffectSpec key) ->
  (root, actor : name) -> (ambient : world) -> (source : Registry name key value world error) ->
  {tag : RuleTag} -> (target : SystemState name key value world error) ->
  (checked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORetire actor) (MkSystemState ambient source) = Just (tag, target)) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request (bindings source) = True ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (registry target) = Nothing,
   provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request (bindings (registry target)) = True,
   registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} target = True)
retireRootCut {name} {key} {world} {error} {value} nameEq keyEq request root actor ambient source {tag} target checked absent guarded =
  case retireSuccessView nameEq keyEq actor ambient source tag target
    (checkedActionProjects nameEq keyEq (ORetire actor) (MkSystemState ambient source) target tag checked) of
    MkRetireSuccessView old found =>
      (trans (lookupReplaceOther @{nameEq} root actor
        (\same => presentAbsentDistinct @{nameEq} actor root source old found absent (sym same)) (retireFiber old) source) absent,
       trans (retireRootGuard nameEq keyEq request actor old source found) guarded,
       checkedActionTargetValid nameEq keyEq (ORetire actor) (MkSystemState ambient source) _ _ checked)

||| Project the exact native Remove and derive the next root's licenses.
public export
0 removeRootCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (request : CoeffectSpec key) ->
  (root, actor : name) -> (ambient : world) -> (source : Registry name key value world error) ->
  {tag : RuleTag} -> (target : SystemState name key value world error) ->
  (checked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORemove actor) (MkSystemState ambient source) = Just (tag, target)) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request (bindings source) = True ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} root (registry target) = Nothing,
   provisionsDisjointFrom {name} {key} {value} {world} {error} @{keyEq} request (bindings (registry target)) = True,
   registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} target = True)
removeRootCut {name} {key} {world} {error} {value} nameEq keyEq request root actor ambient source {tag} target checked absent guarded =
  case removeSuccessView nameEq keyEq actor ambient source tag target
    (checkedActionProjects nameEq keyEq (ORemove actor) (MkSystemState ambient source) target tag checked) of
    MkRemoveSuccessView old found removable leaf =>
      (trans (lookupDeleteOther @{nameEq} root actor
        (\same => presentAbsentDistinct @{nameEq} actor root source old found absent (sym same)) source) absent,
       removeRootGuard nameEq keyEq request actor source guarded,
       checkedActionTargetValid nameEq keyEq (ORemove actor) (MkSystemState ambient source) _ _ checked)

||| A heterogeneous word of actual, checked owner-disjoint control edges.
||| No endpoint frame, second evaluator, or provision premise is stored.
public export
data RootControlWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, finish : SystemState name key value world error} -> Transitions first finish -> Type where
  RootControlEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    {state : SystemState name key value world error} ->
    RootControlWord nameEq keyEq owner {first = state} {finish = state} (NoTransitions {state})
  RootControlRetire :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    (actor : name) -> Not (actor = owner) ->
    (ambient : world) -> (source : Registry name key value world error) ->
    (middle : SystemState name key value world error) -> {finish : SystemState name key value world error} ->
    (0 checked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
      (ORetire actor) (MkSystemState ambient source) = Just (ORetireTag, middle)) ->
    (rest : Transitions middle finish) -> RootControlWord nameEq keyEq owner {first = middle} {finish} rest ->
    RootControlWord nameEq keyEq owner {first = MkSystemState ambient source} {finish} (MoreTransitions (Fired {before = MkSystemState ambient source} {afterState = middle} nameEq keyEq (ORetire actor) ORetireTag checked) rest)
  RootControlRemove :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
    (actor : name) -> Not (actor = owner) ->
    (ambient : world) -> (source : Registry name key value world error) ->
    (middle : SystemState name key value world error) -> {finish : SystemState name key value world error} ->
    (0 checked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
      (ORemove actor) (MkSystemState ambient source) = Just (ORemoveTag, middle)) ->
    (rest : Transitions middle finish) -> RootControlWord nameEq keyEq owner {first = middle} {finish} rest ->
    RootControlWord nameEq keyEq owner {first = MkSystemState ambient source} {finish} (MoreTransitions (Fired {before = MkSystemState ambient source} {afterState = middle} nameEq keyEq (ORemove actor) ORemoveTag checked) rest)

||| Backward freshness needs the reinstated key to differ. The successful
||| removal made that key absent at the target, but it was present before.
public export
0 restoredRootAbsent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (root, removed : name) ->
  (source : Registry name key value world error) -> Not (root = removed) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} root
    (deleteBinding @{nameEq} {value = FiberAt name key value world error} removed source) = Nothing ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing
restoredRootAbsent nameEq root removed source distinct fresh =
  trans (sym (lookupDeleteOther @{nameEq} root removed distinct source)) fresh
