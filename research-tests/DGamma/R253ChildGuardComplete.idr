module DGamma.R253ChildGuardComplete

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R248CheckNoGeneratedChild
import DGamma.R251ReadJust
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine native exclusion suffices for the existing R248 child guard,
||| without identifying its returned witness with a caller's proof.
public export
0 r253ChildGuardComplete :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {child : name} ->
  {initial, final : SystemState name key value world error} -> {body : Transitions initial final} ->
  NoGeneratedChild child body -> isJust (r248CheckNoGeneratedChild nameEq child body) = True
r253ChildGuardComplete nameEq NoGeneratedChildEnd = Refl
r253ChildGuardComplete {name} {key} {world} {error} {value} nameEq {child}
    (NoGeneratedChildStep {first} {middle} (Fired edgeEq keyEq action tag native) rest rejects tail) =
  check action native rejects (r251ReadJust (r248CheckNoGeneratedChild nameEq child rest) (r253ChildGuardComplete nameEq tail))
  where
    0 check : (seen : Action name key value world error) ->
      (0 fired : checkedApplyAction @{edgeEq} @{keyEq} seen first = Just (tag, middle)) ->
      ((parent : name) -> (component : Component key value world error) -> seen = OInsert child (ChildOf parent) component -> Void) ->
      (answer : NoGeneratedChild child rest ** r248CheckNoGeneratedChild nameEq child rest = Just answer) ->
      isJust (r248CheckNoGeneratedChild nameEq child (MoreTransitions (Fired {before = first} {afterState = middle} edgeEq keyEq seen tag fired) rest)) = True
    check (OInsert n Root payload) fired reject (answer ** exact) = rewrite exact in Refl
    check (OInsert n (ChildOf parent) payload) fired reject (answer ** exact) =
      decide (decEq @{nameEq} n child) Refl
      where
        0 decide : (seen : Dec (n = child)) -> decEq @{nameEq} n child = seen ->
          isJust (r248CheckNoGeneratedChild nameEq child
            (MoreTransitions (Fired {before = first} {afterState = middle} edgeEq keyEq (OInsert n (ChildOf parent) payload) tag fired) rest)) = True
        decide (Yes same) observed = void (reject parent payload (cong (\n' => OInsert n' (ChildOf parent) payload) same))
        decide (No different) observed = rewrite exact in rewrite observed in Refl
    check (ORetire n) fired reject (answer ** exact) = rewrite exact in Refl
    check (ORemove n) fired reject (answer ** exact) = rewrite exact in Refl
    check (LBegin n) fired reject (answer ** exact) = rewrite exact in Refl
    check (LAdvance n) fired reject (answer ** exact) = rewrite exact in Refl
    check (LDivert n) fired reject (answer ** exact) = rewrite exact in Refl
    check (LLeave n) fired reject (answer ** exact) = rewrite exact in Refl
    check (LUnload n) fired reject (answer ** exact) = rewrite exact in Refl
