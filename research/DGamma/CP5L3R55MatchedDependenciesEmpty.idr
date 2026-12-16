module DGamma.CP5L3R55MatchedDependenciesEmpty

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R48OriginalYieldAtOffset
import DGamma.CP5L3R48ProgramOffset
import DGamma.CP5L3R48StampedYield
import DGamma.CP5L3R55EmptyResolution
import DGamma.CP5L3R55LocatedOriginAvailable
import DGamma.CP5L3R55OriginalDemandDistinct
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A matched position witnesses an actual successful nonempty stage at
||| the common component. Independence of just the left original suffices
||| here: its fixed view resolves already at the empty start, so the common
||| declaration has no dependencies. An empty program supplies no position.
public export
0 l3r55MatchedDependenciesEmpty :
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
  L3R48ProgramOffset (componentProgram component) offset step rest ->
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} first = True -> bindings (registry first) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  TraceIndependent name key world error value keyEq tapeL ->
  dependencies (componentDependencies component) = []
l3r55MatchedDependenciesEmpty {nameEq} {keyEq} {first} {component} {viewL} pair position
    demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR
    totalL totalR independentL =
  case l3r55LocatedOriginAvailable (stampedYield (l3r48OriginalYieldAtOffset (leftOriginalUndo pair) position))
    independentL (\wanted, index => fst (l3r55OriginalDemandDistinct pair demand protocol alignedL alignedR disciplineL
      disciplineR valid empty quietL quietR noFailureL noFailureR totalL totalR wanted index)) of
    (capability ** read) => l3r55EmptyResolution nameEq keyEq (dependencies (componentDependencies component))
      viewL first empty capability read
