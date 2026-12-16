module DGamma.CP5L3R54OriginalPairSeeds

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R54NativeSeedEmpty
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce R53's exact seed equality on the two native installed pairs.
||| The proofs are unilateral; the pair determines the two genuine reads.
public export
0 l3r54OriginalPairSeeds :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, endL, endR : SystemState name key value world error} -> {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  bindings (registry first) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  TraceIndependent name key world error value keyEq tapeL ->
  TraceIndependent name key world error value keyEq tapeR ->
  ownedValues (nativeSeedTable (leftOriginalUndo pair)) = ownedValues (nativeSeedTable (rightOriginalUndo pair))
l3r54OriginalPairSeeds pair empty alignedL alignedR independentL independentR =
  trans (l3r54NativeSeedEmpty (leftOriginalUndo pair) empty alignedL independentL)
    (sym (l3r54NativeSeedEmpty (rightOriginalUndo pair) empty alignedR independentR))
