module DGamma.CP5L3R64ActiveSelectionProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PartitionUnique
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64FoldProgram
import DGamma.CP5L3R64ProgramRow
import DGamma.CP5L3R64ProgramWord
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the completed program of an actual Active original. Partition
||| uniqueness identifies the selected literal word with any stable
||| selection of the R63 inventory, including the R61 run grouping.
public export
0 l3r64ActiveSelectionProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {physical : Transitions first cut} -> {letters, selected, complement : List (L3R61Forward whole)} ->
  (0 empty : bindings (registry first) = []) -> AlignedTransitions name key world error value nameEq keyEq whole ->
  L3R62Inventory nameEq keyEq whole physical letters -> L3R61Partition actor letters selected complement ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (0 actual : lookupFiber @{nameEq} actor (registry cut) = Just (MkFiber component parent bit table (Active undo view))) ->
  L3R64ProgramWord nameEq keyEq actor component (componentProgram component) [] selected
l3r64ActiveSelectionProgram nameEq keyEq actor empty aligned inventory partitioned {component} actual =
  case l3r64FoldProgram actor empty aligned (prefixPlan inventory) of
    (readWord ** _ ** (readPart, program)) =>
      replace {p = L3R64ProgramWord nameEq keyEq actor component (componentProgram component) []}
        (fst (l3r61PartitionUnique readPart partitioned))
        (replace {p = l3r64ProgramRow nameEq keyEq actor readWord} actual program)
