module DGamma.R253EarlyBeginGuard

import DGamma.Calculus
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A real checked early Begin determines the exact R248 observed guard;
||| no alternate-state readback can satisfy this equation.
public export
0 r253EarlyBeginGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before : SystemState name key value world error) ->
  CheckedEarlyApplication name key world error value nameEq keyEq before (LBegin actor) LBeginTag ->
  isJust (checkedEarlyApplicationObserved name key world error value nameEq keyEq before (LBegin actor) LBeginTag
    (checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before) Refl) = True
r253EarlyBeginGuard {name} {key} {world} {error} {value} nameEq keyEq actor before (MkCheckedEarlyApplication afterState exact) =
  observed (checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before) Refl exact
  where
    0 observed : (seen : Maybe (RuleTag, SystemState name key value world error)) ->
      (tie : checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before = seen) ->
      seen = Just (LBeginTag, afterState) ->
      isJust (checkedEarlyApplicationObserved name key world error value nameEq keyEq before (LBegin actor) LBeginTag seen tie) = True
    observed _ tie Refl = Refl
