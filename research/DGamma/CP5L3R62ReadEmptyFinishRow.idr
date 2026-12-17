module DGamma.CP5L3R62ReadEmptyFinishRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read only the Active destination of an actual checked empty Finish.
||| No pair of cases or neutral/bridge packet is produced here.
public export
0 l3r62ReadEmptyFinishRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (0 source : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading [] undo view))) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LFinishTag, afterState)) ->
  lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Active undo view))
l3r62ReadEmptyFinishRow {name} {key} {world} {error} {value}
    nameEq keyEq actor (MkSystemState ambient rows) afterState component parent bit table undo view source checked =
  readGuard (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
    (MkFiber component parent bit table (Reloading [] undo view)) rows) view) Refl
  where
    0 raw : applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient rows) = Just (LFinishTag, afterState)
    raw = checkedActionProjects nameEq keyEq (LAdvance actor) (MkSystemState ambient rows) afterState LFinishTag checked

    0 readGuard : (seen : Bool) -> targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
      (MkFiber component parent bit table (Reloading [] undo view)) rows) view = seen ->
      lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Active undo view))
    readGuard False mismatch = void (reject (trans (sym observedTag) (cong (map fst) raw)))
      where
        0 observedTag : map fst (applyAction @{nameEq} @{keyEq} (LAdvance actor)
          (the (SystemState name key value world error) (MkSystemState ambient rows))) = Just LDivertTag
        observedTag = rewrite source in rewrite mismatch in Refl

        0 reject : Just LDivertTag = Just LFinishTag -> Void
        reject Refl impossible
    readGuard True matches =
      case justInjective (trans (sym (the
          (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient rows) =
            Just (LFinishTag, MkSystemState ambient (replaceBinding @{nameEq} actor
              (MkFiber component parent bit table (Active undo view)) rows)))
          (rewrite source in rewrite matches in Refl))) raw) of
        Refl => lookupReplacedFiber @{nameEq} actor (MkFiber component parent bit table (Reloading [] undo view))
          (MkFiber component parent bit table (Active undo view)) rows source
