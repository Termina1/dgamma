module DGamma.CP5L3R19ChosenEndpointGuard

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R19ChosenConfluenceResult
import Decidable.Equality

%default total
%unbound_implicits off

||| Twin of CP3StatementChecks.confluenceRenamedEndpointGuard. It returns
||| equivalence at the result's tree and chosen map, not the input raw map.
public export
0 l3r19ChosenEndpointGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  (result : L3R19ChosenConfluenceResult name key world error value protocol nameEq keyEq inputs) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (chosenRegistration result) (chosen (chosenControl result))
l3r19ChosenEndpointGuard {name} {key} {world} {error} {value} {nameEq} {keyEq} result =
  replace {p = \tree => SystemEquivalentByRenamingModuloVestigial name key world error value
    nameEq keyEq tree (chosen (chosenControl result))}
    (sym (exactHistory result)) (chosenEndpoint (chosenControl result))
