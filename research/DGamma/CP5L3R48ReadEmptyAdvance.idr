module DGamma.CP5L3R48ReadEmptyAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48AdvanceRead
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the observed guard on the actual empty-program Advance. A
||| Finish keeps the accumulator literally; a Divert enters Unloading.
public export
0 l3r48ReadEmptyAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (ambient : world) -> (source : Registry name key value world error) ->
  (afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  lookupFiber @{nameEq} actor source = Just (MkFiber component parent bit table (Reloading [] accum view)) ->
  applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) = Just (tag, afterState) ->
  L3R48AdvanceRead nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table accum view [] tag
l3r48ReadEmptyAdvance {name} {key} {world} {error} {value}
    nameEq keyEq actor ambient source afterState tag component parent bit table accum view found raw =
  see (targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
    (MkFiber component parent bit table (Reloading [] accum view)) source) view) Refl
  where
    0 see : (observed : Bool) -> targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
      (MkFiber component parent bit table (Reloading [] accum view)) source) view = observed ->
      L3R48AdvanceRead nameEq keyEq actor (MkSystemState ambient source) afterState component parent bit table accum view [] tag
    see True matches =
      case justInjective (trans (sym (the
          (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) =
            Just (LFinishTag, MkSystemState ambient (replaceBinding @{nameEq} actor
              (MkFiber component parent bit table (Active accum view)) source)))
          (rewrite found in rewrite matches in Refl))) raw) of
        Refl => MkL3R48AdvanceRead (Right (Left (Refl, Refl, lookupReplacedFiber @{nameEq} actor
          (MkFiber component parent bit table (Reloading [] accum view))
          (MkFiber component parent bit table (Active accum view)) source found)))
    see False misses =
      case justInjective (trans (sym (the
          (applyAction @{nameEq} @{keyEq} (LAdvance actor) (MkSystemState ambient source) =
            Just (LDivertTag, MkSystemState ambient (replaceBinding @{nameEq} actor
              (MkFiber component parent bit table (Unloading accum view Nothing)) source)))
          (rewrite found in rewrite misses in Refl))) raw) of
        Refl => MkL3R48AdvanceRead (Left (Right Refl,
          rewrite lookupReplacedFiber @{nameEq} actor (MkFiber component parent bit table (Reloading [] accum view))
            (MkFiber component parent bit table (Unloading accum view Nothing)) source found in Refl))
