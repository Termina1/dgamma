module DGamma.CP5L3R67ClosingDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R67AtClosingBirths
import DGamma.CP5L3R67SelectLeftBirths
import DGamma.CP5L3R67SelectRightBirths
import Decidable.Equality

%default total
%unbound_implicits off

||| The research residual at an actual R37 input. Each direction takes
||| exactly the original portable query and acts on that selector's births.
||| This type is not an edit to the R37 premise or its obligation.
public export
record L3R67ClosingDemand
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 initial, endL, endR : SystemState name key value world error}
  {0 tapeL : Transitions initial endL} {0 tapeR : Transitions initial endR}
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR)
  (0 proposed : L3R37ProposedInput inputs) where
  constructor MkL3R67ClosingDemand
  0 closingFromLeft : (actor : name) -> (stamp : RegistrationGeneration name) ->
    (current : lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp) ->
    (cell : Fiber name key value world error) -> (found : lookupFiber @{nameEq} actor (registry endL) = Just cell) ->
    (parent : name) -> (owned : fiberParent cell = ChildOf parent) ->
    (ordinary : Not (VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL)) ->
    L3R67AtClosingBirths (l3r67SelectLeftBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary)
  0 closingFromRight : (actor : name) -> (stamp : RegistrationGeneration name) ->
    (current : lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp) ->
    (cell : Fiber name key value world error) -> (found : lookupFiber @{nameEq} actor (registry endR) = Just cell) ->
    (parent : name) -> (owned : fiberParent cell = ChildOf parent) ->
    (ordinary : Not (VestigialEndpointGeneration name key world error value nameEq keyEq
      (rightFinalGenerations (generatedRegistrationTree inputs))
      (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR)) ->
    L3R67AtClosingBirths (l3r67SelectRightBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary)
