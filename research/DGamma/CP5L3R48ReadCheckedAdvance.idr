module DGamma.CP5L3R48ReadCheckedAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R48AdvanceRead
import DGamma.CP5L3R48ReadEmptyAdvance
import DGamma.CP5L3R48ReadNonemptyAdvance
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native checked LAdvance readback on the carried literal Reloading row.
||| The program argument is indexed by the exact source lookup, not chosen.
public export
0 l3r48ReadCheckedAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (component : Component key value world error) -> (parent : Parent name) -> (bit : Bool) ->
  (table : OwnedTable key value (componentProvisions component)) ->
  (accum : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (remaining : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading remaining accum view)) ->
  checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (tag, afterState) ->
  L3R48AdvanceRead nameEq keyEq actor before afterState component parent bit table accum view remaining tag
l3r48ReadCheckedAdvance nameEq keyEq actor (MkSystemState ambient source) afterState tag component parent bit table accum view [] found checked =
  l3r48ReadEmptyAdvance nameEq keyEq actor ambient source afterState tag component parent bit table accum view found
    (checkedActionProjects nameEq keyEq (LAdvance actor) (MkSystemState ambient source) afterState tag checked)
l3r48ReadCheckedAdvance nameEq keyEq actor (MkSystemState ambient source) afterState tag component parent bit table accum view (step :: rest) found checked =
  l3r48ReadNonemptyAdvance nameEq keyEq actor ambient source afterState tag component parent bit table accum view step rest found
    (checkedActionProjects nameEq keyEq (LAdvance actor) (MkSystemState ambient source) afterState tag checked)
