module DGamma.CP5L3R8ActualOrchestrationCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP5L3R8FiberYieldCursor
import DGamma.CP5L3R8YieldCursorAt
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native orchestration does not increment a cursor. In particular retiring
||| a currently Reloading actor keeps its exact remaining word.
export
0 l3r8ActualOrchestrationCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (action : Action name key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 actual : applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (case action of
    OInsert actor _ _ => l3r8YieldCursorAt nameEq actor afterState = Nothing
    ORetire actor => l3r8YieldCursorAt nameEq actor afterState = l3r8YieldCursorAt nameEq actor before
    ORemove actor => l3r8YieldCursorAt nameEq actor afterState = Nothing
    _ => ())
l3r8ActualOrchestrationCursor nameEq keyEq (OInsert actor parent component) before afterState tag actual =
  rewrite oInsertResultLookup nameEq keyEq actor parent component before afterState tag actual in Refl
l3r8ActualOrchestrationCursor {name} {key} {world} {error} {value}
  nameEq keyEq (ORetire actor) (MkSystemState ambient source) afterState tag actual =
  case retireSuccessView nameEq keyEq actor ambient source tag afterState actual of
    MkRetireSuccessView fiber found =>
      rewrite lookupReplacedFiber @{nameEq} actor fiber (retireFiber fiber) source found in
      rewrite found in kept fiber
  where
    0 kept : (old : Fiber name key value world error) -> l3r8FiberYieldCursor (retireFiber old) = l3r8FiberYieldCursor old
    kept (MkFiber _ _ _ _ (Inactive _)) = Refl
    kept (MkFiber _ _ _ _ (Reloading _ _ _)) = Refl
    kept (MkFiber _ _ _ _ (Active _ _)) = Refl
    kept (MkFiber _ _ _ _ (Unloading _ _ _)) = Refl
l3r8ActualOrchestrationCursor nameEq keyEq (ORemove actor) (MkSystemState ambient source) afterState tag actual =
  case removeSuccessView nameEq keyEq actor ambient source tag afterState actual of
    MkRemoveSuccessView fiber found _ _ => rewrite DGamma.CP4DeletionSelectedOwn.lookupDeleteSelf @{nameEq} actor source in Refl
l3r8ActualOrchestrationCursor _ _ (LBegin _) _ _ _ _ = ()
l3r8ActualOrchestrationCursor _ _ (LAdvance _) _ _ _ _ = ()
l3r8ActualOrchestrationCursor _ _ (LDivert _) _ _ _ _ = ()
l3r8ActualOrchestrationCursor _ _ (LLeave _) _ _ _ _ = ()
l3r8ActualOrchestrationCursor _ _ (LUnload _) _ _ _ _ = ()
