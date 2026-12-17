module DGamma.CP5L3R62RaiseInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP5L3R60NeutralCheck
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ReadRaisedRow
import DGamma.CP5L3R62CarryRunningToUnload
import DGamma.CP5L3R62FrameInventory
import DGamma.CP5L3R62Inventory
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Integrate only the no-push Raise case at its observed nonempty source.
||| The actual failure and unchanged accumulator come from the row reader.
public export
0 l3r62RaiseInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {letters : List (L3R61Forward whole)} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  (0 source : lookupFiber @{nameEq} actor (registry before) = Just (MkFiber component parent bit table (Reloading (step :: rest) undo view))) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) before = Just (LRaiseTag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LRaiseTag checked) remaining) = whole) ->
  L3R62Inventory nameEq keyEq whole physical letters ->
  L3R62Inventory nameEq keyEq whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LRaiseTag checked) NoTransitions)) letters
l3r62RaiseInventory nameEq keyEq actor {before} {afterState} physical {component} {parent} {bit} {table} {undo} {view} {step} {rest}
    source checked remaining split previous =
  case l3r61ReadRaisedRow nameEq keyEq actor before afterState component parent bit table undo view step rest source checked of
    (failure ** found) => case actualTransitionEffectFrame nameEq keyEq (LAdvance actor) LRaiseTag before afterState checked of
      MkActualEffectFrame (PartialDefined related) =>
        l3r62FrameInventory nameEq keyEq physical (LAdvance actor) LRaiseTag checked remaining split Refl related
          (l3r62CarryRunningToUnload nameEq keyEq actor (LAdvance actor) LRaiseTag checked source found related) previous
