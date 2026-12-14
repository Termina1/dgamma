module DGamma.CP5L3R8ActualRecoveryCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R8FiberYieldCursor
import DGamma.CP5L3R8YieldCursorAt
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Successful owner recovery rules cannot leave a Reloading cursor.
export
0 l3r8ActualRecoveryCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (action : Action name key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 actual : applyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (case action of
    LDivert actor => l3r8YieldCursorAt nameEq actor afterState = Nothing
    LLeave actor => l3r8YieldCursorAt nameEq actor afterState = Nothing
    LUnload actor => l3r8YieldCursorAt nameEq actor afterState = Nothing
    _ => ())
l3r8ActualRecoveryCursor {name} {key} {world} {error} {value}
  nameEq keyEq (LDivert actor) before afterState tag actual =
  observe (lookupFiber @{nameEq} actor (registry afterState)) Refl
  where
    0 observe : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry afterState) = observed -> l3r8YieldCursorAt nameEq actor afterState = Nothing
    observe Nothing found = rewrite found in Refl
    observe (Just (MkFiber _ _ _ _ (Inactive _))) found = rewrite found in Refl
    observe (Just (MkFiber _ _ _ _ (Active _ _))) found = rewrite found in Refl
    observe (Just (MkFiber _ _ _ _ (Unloading _ _ _))) found = rewrite found in Refl
    observe (Just (MkFiber _ _ _ _ (Reloading _ _ _))) found =
      case successfulLDivertTag nameEq keyEq actor before afterState tag actual of
        Refl => case trans (sym (rewrite found in Refl))
          (divertUnloading (abortDivertStructureTheorem nameEq keyEq actor before afterState actual)) of
            Refl impossible
l3r8ActualRecoveryCursor {name} {key} {world} {error} {value}
  nameEq keyEq (LLeave actor) before@(MkSystemState ambient source) afterState tag actual =
  observe (lookupFiber @{nameEq} actor source) Refl
  where
    0 missing : applyAction @{nameEq} @{keyEq} (LLeave actor) before = Nothing -> l3r8YieldCursorAt nameEq actor afterState = Nothing
    missing exact = case trans (sym exact) actual of Refl impossible

    0 observe : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor source = observed -> l3r8YieldCursorAt nameEq actor afterState = Nothing
    observe Nothing found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Inactive _))) found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Reloading _ _ _))) found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Unloading _ _ _))) found = missing (rewrite found in Refl)
    observe (Just active@(MkFiber component parent retiredFlag table (Active accumulator view))) found =
      considered (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq} active source) view) Refl
      where
        0 considered : (target : Bool) -> targetMatches @{nameEq}
          (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Active accumulator view)) source) view = target ->
          l3r8YieldCursorAt nameEq actor afterState = Nothing
        considered True exact = missing (rewrite found in rewrite exact in Refl)
        considered False exact = landet (rewrite found in rewrite exact in Refl)
          where
            0 landet : applyAction @{nameEq} @{keyEq} (LLeave actor) before = Just (LLeaveTag,
              MkSystemState ambient (replaceBinding @{nameEq} actor (MkFiber component parent retiredFlag table
                (Unloading accumulator view Nothing)) source)) -> l3r8YieldCursorAt nameEq actor afterState = Nothing
            landet expected = case justInjective (trans (sym expected) actual) of
              Refl => rewrite lookupReplacedFiber @{nameEq} actor (MkFiber component parent retiredFlag table (Active accumulator view))
                (MkFiber component parent retiredFlag table (Unloading accumulator view Nothing)) source found in Refl
l3r8ActualRecoveryCursor {name} {key} {world} {error} {value}
  nameEq keyEq (LUnload actor) before afterState tag actual =
  case lUnloadBoundary nameEq keyEq actor before afterState tag actual of
    (_, _, inactive) => observe (lookupFiber @{nameEq} actor (registry afterState)) Refl inactive
  where
    0 observe : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor (registry afterState) = observed ->
      installedAt @{nameEq} actor afterState = False -> l3r8YieldCursorAt nameEq actor afterState = Nothing
    observe Nothing found _ = rewrite found in Refl
    observe (Just (MkFiber _ _ _ _ (Inactive _))) found _ = rewrite found in Refl
    observe (Just (MkFiber _ _ _ _ (Active _ _))) found _ = rewrite found in Refl
    observe (Just (MkFiber _ _ _ _ (Unloading _ _ _))) found _ = rewrite found in Refl
    observe (Just (MkFiber _ _ _ _ (Reloading _ _ _))) found installed =
      case trans (sym (the (installedAt @{nameEq} actor afterState = True) (rewrite found in Refl))) installed of Refl impossible
l3r8ActualRecoveryCursor _ _ (OInsert _ _ _) _ _ _ _ = ()
l3r8ActualRecoveryCursor _ _ (ORetire _) _ _ _ _ = ()
l3r8ActualRecoveryCursor _ _ (ORemove _) _ _ _ _ = ()
l3r8ActualRecoveryCursor _ _ (LBegin _) _ _ _ _ = ()
l3r8ActualRecoveryCursor _ _ (LAdvance _) _ _ _ _ = ()
