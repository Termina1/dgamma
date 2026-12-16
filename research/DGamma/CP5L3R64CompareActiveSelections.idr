module DGamma.CP5L3R64CompareActiveSelections

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R58FirstExchangeNoDemand
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61Run
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R64ActiveSelectionProgram
import DGamma.CP5L3R64CompareProgramRuns
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use two authentic original Active hits and the actual inventory
||| selections. The original first exchanged nonempty head proves empty
||| demand only when the program actually has a head. The comparison uses
||| the two supplied defined projected runs, not a physical paired span.
public export
0 l3r64CompareActiveSelections :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> (actor : name) ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL ->
  (0 empty : bindings (registry initial) = []) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL -> AlignedTransitions name key world error value nameEq keyEq tapeR ->
  TraceIndependent name key world error value keyEq tapeL ->
  {lettersL, selectedL, complementL : List (L3R61Forward tapeL)} ->
  {lettersR, selectedR, complementR : List (L3R61Forward tapeR)} ->
  L3R62Inventory nameEq keyEq tapeL tapeL lettersL -> L3R62Inventory nameEq keyEq tapeR tapeR lettersR ->
  L3R61Partition actor lettersL selectedL complementL ->
  L3R61Partition (renameForward (currentNameBijection (endpointRenaming inputs)) actor) lettersR selectedR complementR ->
  (inL, inR, outL, outR : EffectState name key value world) ->
  L3R61Run tapeL selectedL inL outL -> L3R61Run tapeR selectedR inR outR ->
  effectAmbient inL = effectAmbient inR ->
  bindings (effectTables inL actor) = bindings (effectTables inR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (effectAmbient outL = effectAmbient outR,
   bindings (effectTables outL actor) = bindings (effectTables outR (renameForward (currentNameBijection (endpointRenaming inputs)) actor)),
   (watcher : name) -> (0 apart : Not (watcher = actor)) -> bindings (effectTables outL watcher) = bindings (effectTables inL watcher),
   (watcher : name) -> (0 apart : Not (watcher = renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
     bindings (effectTables outR watcher) = bindings (effectTables inR watcher))
l3r64CompareActiveSelections {name} {key} {world} {error} {value} {nameEq} {keyEq} {inputs} actor {component}
    pair empty alignedL alignedR independentL inventoryL inventoryR partL partR inL inR outL outR runL runR ambient rows =
  l3r64CompareProgramRuns (componentProgram component) demandAtHead
    (l3r64ActiveSelectionProgram nameEq keyEq actor empty alignedL inventoryL partL
      (originalUndoLookup (leftOriginalUndo pair)))
    (l3r64ActiveSelectionProgram nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
      empty alignedR inventoryR partR (originalUndoLookup (rightOriginalUndo pair)))
    inL inR outL outR runL runR ambient rows
  where
    0 demandAtHead : {head : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {tail : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      componentProgram component = head :: tail -> dependencies (componentDependencies component) = []
    demandAtHead {head} {tail} exact = l3r58FirstExchangeNoDemand (leftOriginalUndo pair)
      (replace {p = \code => L3R48ProgramOffset code Z head tail} (sym exact) L3R48OffsetHere) empty alignedL independentL
