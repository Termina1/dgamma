module DGamma.CP5L3R64RemainingActiveProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62EraseForeign
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64ActiveSelectionProgram
import DGamma.CP5L3R64GroupedOriginal
import DGamma.CP5L3R64ProgramWord
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Any other actual Active original retains its exact stable selection
||| after one grouping. The complete program evidence and both partitions
||| identify the very same word, before and after the other block peels.
public export
0 l3r64RemainingActiveProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {source : EffectState name key value world} -> (grouped : L3R64GroupedOriginal nameEq keyEq whole actor source) ->
  (watcher : name) -> (0 apart : Not (actor = watcher)) ->
  (0 empty : bindings (registry first) = []) -> AlignedTransitions name key world error value nameEq keyEq whole ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (0 actual : lookupFiber @{nameEq} watcher (registry last) = Just (MkFiber component parent bit table (Active undo view))) ->
  (selected : List (L3R61Forward whole) ** priorRest : List (L3R61Forward whole) ** residualRest : List (L3R61Forward whole) **
    (L3R61Partition watcher (groupWord grouped) selected priorRest,
     L3R61Partition watcher (groupRemaining grouped) selected residualRest,
     L3R64ProgramWord nameEq keyEq watcher component (componentProgram component) [] selected))
l3r64RemainingActiveProgram {nameEq} {keyEq} grouped watcher apart empty aligned actual =
  case actorInventory (groupInventory grouped) watcher of
    (selected ** priorRest ** (before, _)) => case l3r62EraseForeign apart (groupPartition grouped) before of
      (residualRest ** survives) => (selected ** priorRest ** residualRest ** (before, survives,
        l3r64ActiveSelectionProgram nameEq keyEq watcher empty aligned (groupInventory grouped) before actual))
