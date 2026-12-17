module DGamma.CP5L3R53RankedBoundaryCapability

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R52BoundaryCapabilityAgreement
import DGamma.CP5L3R52OriginalBoundaryPayloadCriterion
import DGamma.CP5L3R53LowerLocalInputs
import DGamma.CP5L3R53RankedEndpointPayloads
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce just the R51 capability-only field at the true prior cuts.
||| The recursive obligation is local to strictly smaller actors; this
||| does not compare the consumer's ambient and own input.
public export
0 l3r53RankedBoundaryCapability :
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
  {rank : Nat} -> registrationRank protocol component = Just rank -> L3R53LowerLocalInputs inputs protocol rank ->
  L3R52BoundaryCapabilityAgreement pair position
l3r53RankedBoundaryCapability pair position demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
    noFailureL noFailureR totalL totalR consumerRank observe =
  snd (l3r52OriginalBoundaryPayloadCriterion pair position demand protocol alignedL alignedR disciplineL disciplineR valid empty
    quietL quietR noFailureL noFailureR totalL totalR)
    (l3r53RankedEndpointPayloads pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
      noFailureL noFailureR totalL totalR consumerRank observe)
