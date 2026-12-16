module DGamma.CP5L3R53NoDependencyBoundary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51OriginalSpanAtOffset
import DGamma.CP5L3R52BoundaryCapabilityAgreement
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Empty declarations give the actual empty capability at both original
||| boundaries, without any requirement on lower actors or local inputs.
public export
0 l3r53NoDependencyBoundary :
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
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  (position : L3R48ProgramOffset (componentProgram component) offset step rest) ->
  dependencies (componentDependencies component) = [] -> L3R52BoundaryCapabilityAgreement pair position
l3r53NoDependencyBoundary {name} {key} {world} {value} {nameEq} {keyEq} {viewL} pair position noDeps =
  compareEmpty viewL (peerUndoView pair)
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (leftOriginalUndo pair) position)))
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (rightOriginalUndo pair) position))) noDeps
  where
    0 compareEmpty : {deps : List key} ->
      (leftView, rightView : View name deps) -> (left, right : EffectState name key value world) -> deps = [] ->
      resolveEffectValues @{keyEq} deps leftView left = resolveEffectValues @{keyEq} deps rightView right
    compareEmpty EmptyView EmptyView _ _ _ = Refl
    compareEmpty (ProviderView _ _) _ _ _ Refl impossible
