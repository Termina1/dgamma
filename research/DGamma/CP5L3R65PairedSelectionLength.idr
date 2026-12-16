module DGamma.CP5L3R65PairedSelectionLength

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64ActiveSelectionProgram
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65Capital
import DGamma.CP5L3R65ProgramLength
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Both literal original selections complete the same actual program.
||| This includes zero code positions; a nonempty selection on one side
||| alone is therefore impossible when both selections are complete.
public export
0 l3r65PairedSelectionLength :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> L3R65Capital inputs ->
  (actor : name) -> {row : L3R65ActiveRow nameEq endL actor} ->
  L3R48OriginalUndoPair inputs actor (activeComponent row) (activeParent row) (activeBit row)
    (activeTable row) (activeUndo row) (activeView row) ->
  {originalL, chosenL, othersL : List (L3R61Forward tapeL)} ->
  {originalR, chosenR, othersR : List (L3R61Forward tapeR)} ->
  L3R62Inventory nameEq keyEq tapeL tapeL originalL -> L3R62Inventory nameEq keyEq tapeR tapeR originalR ->
  L3R61Partition actor originalL chosenL othersL ->
  L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) originalR chosenR othersR ->
  length chosenL = length chosenR
l3r65PairedSelectionLength {nameEq} {keyEq} {inputs} cap actor pair inventoryL inventoryR partL partR =
  trans (l3r65ProgramLength (l3r64ActiveSelectionProgram nameEq keyEq actor (originalEmpty cap) (originalAlignedL cap)
    inventoryL partL (originalUndoLookup (leftOriginalUndo pair))))
    (sym (l3r65ProgramLength (l3r64ActiveSelectionProgram nameEq keyEq
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (originalEmpty cap) (originalAlignedR cap)
      inventoryR partR (originalUndoLookup (rightOriginalUndo pair)))))
