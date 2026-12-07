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

||| Begin's local payload really comes from the source fiber and the resolved
||| view. The installed lookup, inactivity and resolution are independent
||| local equations, not equations about the Begin destination.
export
0 nativeBeginRawAtFound : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (source : SystemState name key value world error) -> (fiber : Fiber name key value world error) ->
  (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (0 found : lookupFiber @{nameEq} actor (registry source) = Just fiber) ->
  (0 inactive : fiberLifecycle fiber = Inactive Nothing) ->
  (0 resolves : targetFiber @{nameEq} @{keyEq} fiber (registry source) = Just view) ->
  applyAction @{nameEq} @{keyEq} (LBegin actor) source = Just (LBeginTag,
    MkSystemState (worldState source) (replaceBinding @{nameEq} actor
      (setFiberLifecycle fiber (Reloading (componentProgram (fiberComponent fiber)) id view)) (registry source)))
nativeBeginRawAtFound nameEq keyEq actor source fiber view found inactive resolves =
  rewrite found in rewrite inactive in rewrite resolves in Refl

||| Only the empty-program LFinish branch. It preserves ambient and the
||| dynamic table; a nonempty effectful step must NOT use this shape lemma.
export
0 nativeEmptyFinishRawAtFound : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (source : SystemState name key value world error) -> (fiber : Fiber name key value world error) ->
  (accumulator : LocalState key value world (componentProvisions (fiberComponent fiber)) ->
    LocalState key value world (componentProvisions (fiberComponent fiber))) ->
  (view : View name (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (0 found : lookupFiber @{nameEq} actor (registry source) = Just fiber) ->
  (0 terminal : fiberLifecycle fiber = Reloading [] accumulator view) ->
  (0 matches : targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} fiber (registry source)) view = True) ->
  applyAction @{nameEq} @{keyEq} (LAdvance actor) source = Just (LFinishTag,
    MkSystemState (worldState source) (replaceBinding @{nameEq} actor
      (setFiberLifecycle fiber (Active accumulator view)) (registry source)))
nativeEmptyFinishRawAtFound nameEq keyEq actor source fiber accumulator view found terminal matches =
  rewrite found in rewrite terminal in rewrite matches in Refl
