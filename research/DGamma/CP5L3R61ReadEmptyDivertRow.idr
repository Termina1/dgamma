module DGamma.CP5L3R61ReadEmptyDivertRow

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Empty Advance to Divert carries the prior accumulator and table
||| unchanged, unlike a successful landing from a nonempty program.
public export
0 l3r61ReadEmptyDivertRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (0 found : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading [] accum view))) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LDivertTag, afterState)) ->
  lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Unloading accum view Nothing))
l3r61ReadEmptyDivertRow {name} {key} {world} {error} {value}
    nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table accum view found checked =
  see (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
    (MkFiber component parent bit table (Reloading [] accum view)) source) view) Refl
  where
    0 raw : applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) = Just (LDivertTag, afterState)
    raw = checkedActionProjects nameEq keyEq (LAdvance actor) (MkSystemState ambient source) afterState LDivertTag checked

    0 see : (observed : Bool) -> targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
      (MkFiber component parent bit table (Reloading [] accum view)) source) view = observed ->
      lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table (Unloading accum view Nothing))
    see True matches = void (reject (trans (sym observedTag) (cong (map fst) raw)))
      where
        0 observedTag : map fst (applyAction @{nameEq} @{keyEq} (LAdvance actor)
          (the (SystemState name key value world error) (MkSystemState ambient source))) = Just LFinishTag
        observedTag = rewrite found in rewrite matches in Refl
        0 reject : Just LFinishTag = Just LDivertTag -> Void
        reject Refl impossible
    see False misses =
      case justInjective (trans (sym (the
          (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) =
            Just (LDivertTag, MkSystemState ambient (replaceBinding @{nameEq} actor
              (MkFiber component parent bit table (Unloading accum view Nothing)) source)))
          (rewrite found in rewrite misses in Refl))) raw) of
        Refl => lookupReplacedFiber @{nameEq} actor (MkFiber component parent bit table (Reloading [] accum view))
          (MkFiber component parent bit table (Unloading accum view Nothing)) source found
