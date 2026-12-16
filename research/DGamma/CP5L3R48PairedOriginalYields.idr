module DGamma.CP5L3R48PairedOriginalYields

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import Decidable.Equality

%default total
%unbound_implicits off

||| Use a single literal offset on the shared component's program. Each
||| original supplies its own physical location, capability, and stamp;
||| the two locations need not be at the same physical time or state.
public export
0 l3r48PairedOriginalYields :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {offset : Nat} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  L3R48ProgramOffset (componentProgram component) offset step rest ->
  ( L3R48StampedYield nameEq keyEq actor tapeL component viewL step rest (openingStamp (originalUndoGeneration (leftOriginalUndo pair))),
    L3R48StampedYield nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
      tapeR component (peerUndoView pair) step rest (openingStamp (originalUndoGeneration (rightOriginalUndo pair))) )
l3r48PairedOriginalYields pair position =
  (l3r48OriginalYieldAtOffset (leftOriginalUndo pair) position, l3r48OriginalYieldAtOffset (rightOriginalUndo pair) position)
