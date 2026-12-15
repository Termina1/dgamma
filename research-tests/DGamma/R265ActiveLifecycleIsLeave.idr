module DGamma.R265ActiveLifecycleIsLeave

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R265ActiveAt
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| At an exact Active row, checked Begin, Advance, Divert and Unload
||| are impossible. A remaining lifecycle request must be Leave; this
||| does not assert that the separate Leave guard succeeds.
public export
0 r265ActiveLifecycleIsLeave : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, next : SystemState name key value world error) -> (request : Action name key value world error) ->
  R265ActiveAt nameEq (actionOwner request) before -> isLifecycleAction request = True -> (tag : RuleTag) ->
  checkedApplyAction @{nameEq} @{keyEq} request before = Just (tag, next) ->
  request = LLeave (actionOwner request)
r265ActiveLifecycleIsLeave _ _ _ _ (OInsert _ _ _) _ life _ _ = void (uninhabited life)
r265ActiveLifecycleIsLeave _ _ _ _ (ORetire _) _ life _ _ = void (uninhabited life)
r265ActiveLifecycleIsLeave _ _ _ _ (ORemove _) _ life _ _ = void (uninhabited life)
r265ActiveLifecycleIsLeave nameEq keyEq before next (LBegin owner) (MkR265ActiveAt _ _ _ _ _ _ found) _ tag checked =
  void (nothingIsNotJust (trans (sym (rewrite found in Refl))
    (checkedActionProjects nameEq keyEq (LBegin owner) before next tag checked)))
r265ActiveLifecycleIsLeave nameEq keyEq before next (LAdvance owner) (MkR265ActiveAt _ _ _ _ _ _ found) _ tag checked =
  void (nothingIsNotJust (trans (sym (rewrite found in Refl))
    (checkedActionProjects nameEq keyEq (LAdvance owner) before next tag checked)))
r265ActiveLifecycleIsLeave nameEq keyEq before next (LDivert owner) (MkR265ActiveAt _ _ _ _ _ _ found) _ tag checked =
  void (nothingIsNotJust (trans (sym (rewrite found in Refl))
    (checkedActionProjects nameEq keyEq (LDivert owner) before next tag checked)))
r265ActiveLifecycleIsLeave _ _ _ _ (LLeave _) _ _ _ _ = Refl
r265ActiveLifecycleIsLeave nameEq keyEq before next (LUnload owner) (MkR265ActiveAt _ _ _ _ _ _ found) _ tag checked =
  void (nothingIsNotJust (trans (sym (rewrite found in Refl))
    (checkedActionProjects nameEq keyEq (LUnload owner) before next tag checked)))
