module DGamma.CP5L3R63AdvanceNonemptyInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48ReadNonemptyAdvance
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62RaiseInventory
import DGamma.CP5L3R63LandingAtSplit
import DGamma.CP5L3R63MatchedAtSplit
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Integrate only a checked nonempty Advance. Use the actual callback
||| readback to select the distinct inventory updates; return no classifier.
public export
0 l3r63AdvanceNonemptyInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState)) ->
  (remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) remaining) = whole) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (0 found : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading (step :: rest) undo view))) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  (nextWord : List (L3R61Forward whole) ** L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) tag checked) NoTransitions)) nextWord)
l3r63AdvanceNonemptyInventory nameEq keyEq actor {before = MkSystemState ambient rows} {afterState} physical {letters} tag checked remaining split
    component parent bit table undo view step rest found previous =
  case advanceRead (l3r48ReadNonemptyAdvance nameEq keyEq actor ambient rows afterState tag component parent bit table undo view step rest found
      (checkedActionProjects nameEq keyEq (LAdvance actor) (MkSystemState ambient rows) afterState tag checked)) of
    Left (Left rule, _) => case rule of
      Refl => (letters ** l3r62RaiseInventory nameEq keyEq actor physical found checked remaining split previous)
    Left (Right rule, _) => case rule of
      Refl => l3r63LandingAtSplit nameEq keyEq actor physical checked remaining split component parent bit table undo view step rest found previous
    Right (Left (empty, _, _)) => case empty of Refl impossible
    Right (Right (_ ** _ ** yielded ** (Refl, destination))) =>
      l3r63MatchedAtSplit nameEq keyEq actor physical tag checked remaining split
        (MkL3R48NativeYield parent bit table tag checked Refl found yielded destination) previous
