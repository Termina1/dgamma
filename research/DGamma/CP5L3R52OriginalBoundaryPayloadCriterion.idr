module DGamma.CP5L3R52OriginalBoundaryPayloadCriterion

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
import DGamma.CP5L3R52BoundaryCapability
import DGamma.CP5L3R52BoundaryCapabilityAgreement
import DGamma.CP5L3R52EndpointPayloadCriterion
import DGamma.CP5L3R52MappedProviderReads
import DGamma.CP5L3R52OriginalMappedProvider
import DGamma.CP5L3R52RequiredProviderPayloads
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| On a matched original offset, the R51 capability-only field is
||| equivalent to successful payload agreement at the actual endpoint
||| providers for the demanded keys. This does not compare local inputs.
public export
0 l3r52OriginalBoundaryPayloadCriterion :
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
  ( (L3R52BoundaryCapabilityAgreement pair position -> L3R52RequiredProviderPayloads nameEq keyEq
      (currentNameBijection (endpointRenaming inputs)) endL endR (dependencies (componentDependencies component))),
    (L3R52RequiredProviderPayloads nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR
      (dependencies (componentDependencies component)) -> L3R52BoundaryCapabilityAgreement pair position) )
l3r52OriginalBoundaryPayloadCriterion {nameEq} {keyEq} {endL} {endR} {inputs} {component} {viewL}
    pair position demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR totalL totalR =
  case l3r52BoundaryCapability (leftOriginalUndo pair) position alignedL valid of
    (valuesL ** (cutReadL, endReadL)) => case l3r52BoundaryCapability (rightOriginalUndo pair) position alignedR valid of
      (_ ** (cutReadR, endReadR)) =>
        case l3r52EndpointPayloadCriterion nameEq keyEq (currentNameBijection (endpointRenaming inputs))
          (dependencies (componentDependencies component)) endL endR viewL (peerUndoView pair)
          (l3r52OriginalMappedProvider pair demand protocol alignedL alignedR disciplineL disciplineR
            valid empty quietL quietR noFailureL noFailureR totalL totalR) valuesL endReadL of
              (necessary, sufficient) =>
                ( \same => necessary (trans (trans endReadL (sym cutReadL)) (trans same (trans cutReadR (sym endReadR)))),
                  \residual => trans (trans cutReadL (sym endReadL)) (trans (sufficient residual) (trans endReadR (sym cutReadR))) )
