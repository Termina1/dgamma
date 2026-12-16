module DGamma.CP5L3R52BoundaryCapabilityAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51OriginalSpanAtOffset
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Exactly the capability field of R51 matched observations, separate
||| from the local ambient and own table field.
public export
0 L3R52BoundaryCapabilityAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {offset : Nat} ->
  L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL ->
  L3R48ProgramOffset (componentProgram component) offset step rest -> Type
L3R52BoundaryCapabilityAgreement {nameEq} {keyEq} {component} {viewL} pair position =
  resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) viewL
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (leftOriginalUndo pair) position))) =
  resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) (peerUndoView pair)
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (rightOriginalUndo pair) position)))
