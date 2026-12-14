module DGamma.CP5L3R8ActualBeginCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R8FiberYieldCursor
import DGamma.CP5L3R8YieldCursorAt
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A native successful Begin resets the cursor to the full declared word.
export
0 l3r8ActualBeginCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (0 actual : applyAction @{nameEq} @{keyEq} (LBegin actor) before = Just (tag, afterState)) ->
  (word : List (Maybe Nat) ** l3r8YieldCursorAt nameEq actor afterState = Just (word, word))
l3r8ActualBeginCursor {name} {key} {world} {error} {value}
  nameEq keyEq actor before@(MkSystemState ambient source) afterState tag actual =
  observe (lookupFiber @{nameEq} actor source) Refl
  where
    0 missing : applyAction @{nameEq} @{keyEq} (LBegin actor) before = Nothing ->
      (word : List (Maybe Nat) ** l3r8YieldCursorAt nameEq actor afterState = Just (word, word))
    missing exact = case trans (sym exact) actual of Refl impossible

    0 observe : (observed : Maybe (Fiber name key value world error)) ->
      lookupFiber @{nameEq} actor source = observed ->
      (word : List (Maybe Nat) ** l3r8YieldCursorAt nameEq actor afterState = Just (word, word))
    observe Nothing found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Inactive (Just _)))) found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Reloading _ _ _))) found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Active _ _))) found = missing (rewrite found in Refl)
    observe (Just (MkFiber _ _ _ _ (Unloading _ _ _))) found = missing (rewrite found in Refl)
    observe (Just (MkFiber component parent retiredFlag table (Inactive Nothing))) found =
      resolved (targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Inactive Nothing)) source) Refl
      where
        0 resolved : (observed : Maybe (View name (dependencies (componentDependencies component)))) ->
          targetFiber @{nameEq} @{keyEq} (MkFiber component parent retiredFlag table (Inactive Nothing)) source = observed ->
          (word : List (Maybe Nat) ** l3r8YieldCursorAt nameEq actor afterState = Just (word, word))
        resolved Nothing exact = missing (rewrite found in rewrite exact in Refl)
        resolved (Just view) exact = landed view (rewrite found in rewrite exact in Refl)
          where
            0 landed : (target : View name (dependencies (componentDependencies component))) ->
              applyAction @{nameEq} @{keyEq} (LBegin actor) before =
                Just (LBeginTag, MkSystemState ambient (replaceBinding @{nameEq} actor
                  (setFiberLifecycle (MkFiber component parent retiredFlag table (Inactive Nothing))
                    (Reloading (componentProgram component) id target)) source)) ->
              (word : List (Maybe Nat) ** l3r8YieldCursorAt nameEq actor afterState = Just (word, word))
            landed target raw = case justInjective (trans (sym raw) actual) of
              Refl => (map registrationYieldTag (componentProgram component) **
                rewrite lookupReplacedFiber @{nameEq} actor (MkFiber component parent retiredFlag table (Inactive Nothing))
                  (setFiberLifecycle (MkFiber component parent retiredFlag table (Inactive Nothing))
                    (Reloading (componentProgram component) id target)) source found in Refl)
