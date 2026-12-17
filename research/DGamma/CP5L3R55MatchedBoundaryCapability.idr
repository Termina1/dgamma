module DGamma.CP5L3R55MatchedBoundaryCapability

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48OpeningGeneration
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R51OriginalSpan
import DGamma.CP5L3R51OriginalSpanAtOffset
import DGamma.CP5L3R52BoundaryCapabilityAgreement
import DGamma.CP5L3R53NoDependencyBoundary
import DGamma.CP5L3R55MatchedDependenciesEmpty
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply exactly R51's boundary capability field at the two computed
||| anchors. No forward-output law, ambient or restricted-own-input
||| equality is used or returned.
public export
0 l3r55MatchedBoundaryCapability :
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
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} first = True -> bindings (registry first) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  TraceIndependent name key world error value keyEq tapeL ->
  resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) viewL
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (leftOriginalUndo pair) position))) =
  resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) (peerUndoView pair)
    (projectEffectState @{nameEq} (originalAnchor (l3r51OriginalSpanAtOffset (rightOriginalUndo pair) position)))
l3r55MatchedBoundaryCapability pair position demand protocol alignedL alignedR disciplineL disciplineR valid
    empty quietL quietR noFailureL noFailureR totalL totalR independentL =
  l3r53NoDependencyBoundary pair position (l3r55MatchedDependenciesEmpty pair position demand protocol alignedL alignedR
    disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR totalL totalR independentL)
