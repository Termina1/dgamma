module DGamma.CP5L3R54LowerLocalInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R53LowerLocalInputs
import DGamma.CP5L3R53OwnTableLocalInputs
import DGamma.CP5L3R53OwnTableObservation
import DGamma.CP5L3R54OriginalPairSeeds
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply R53's existing lower-pair interface with its native Begin-seed
||| field derived. The remaining selected forward-output law is not proved
||| by recovery and is not the R51 ambient/restricted-own-input field.
public export
0 l3r54LowerLocalInputs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, endL, endR : SystemState name key value world error} -> {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (protocol : RegistrationProtocol key value world error) -> (bound : Nat) ->
  bindings (registry first) = [] ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  TraceIndependent name key world error value keyEq tapeL ->
  TraceIndependent name key world error value keyEq tapeR ->
  ({actor : name} -> {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
    {tableL : OwnedTable key value (componentProvisions component)} ->
    {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
    {viewL : View name (dependencies (componentDependencies component))} -> {rank : Nat} ->
    (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
    registrationRank protocol component = Just rank -> LT rank bound ->
    (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    Elem step (componentProgram component) -> L3R53OwnTableObservation keyEq step) ->
  L3R53LowerLocalInputs inputs protocol bound
l3r54LowerLocalInputs inputs protocol bound empty alignedL alignedR independentL independentR forwardLaw =
  \pair, declared, below => (l3r54OriginalPairSeeds pair empty alignedL alignedR independentL independentR,
    forwardLaw pair declared below)
