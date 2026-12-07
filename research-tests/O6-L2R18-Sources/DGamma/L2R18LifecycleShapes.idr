module DGamma.L2R18LifecycleShapes

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R14ActionShapes
import DGamma.L2R15OperationSnapshots
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Given a raw local-replacement calculation, the actual checked edge
||| determines the target. No checked endpoint equality is an input.
export
0 nativeReplacementFromRaw : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (source, target : SystemState name key value world error) ->
  (payload : Fiber name key value world error) ->
  (0 actual : checkedApplyAction @{nameEq} @{keyEq} action source = Just (tag, target)) ->
  (0 evaluated : applyAction @{nameEq} @{keyEq} action source = Just (tag,
    MkSystemState (worldState source) (replaceBinding @{nameEq} actor payload (registry source)))) ->
  NativeActionShape name key world error value nameEq keyEq action source tag
    (MkRuntimeSnapshot (worldState source) (replaceEntries @{nameEq} actor payload (bindings (registry source))))
nativeReplacementFromRaw nameEq keyEq actor action tag source target payload actual evaluated =
  MkNativeActionShape (MkSystemState (worldState source) (replaceBinding @{nameEq} actor payload (registry source)))
    (trans actual (cong Just (justInjective (trans (sym (checkedActionProjects nameEq keyEq action source target tag actual)) evaluated))))
    (nativeReplaceSnapshot nameEq actor payload (worldState source) (registry source))
