module DGamma.CP5L3R68ClosingRawDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37ProposedInput
import DGamma.CP5L3R67SelectLeftBirths
import DGamma.CP5L3R67SelectRightBirths
import DGamma.CP5L3R67SelectedBirths
import DGamma.CP5L3R68AtClosingRaw
import Decidable.Equality

%default total
%unbound_implicits off

||| Diagnostic form of the R67 residue. Both left and right query guards
||| are unchanged; each conclusion is about those selectors' observed
||| parents, not some chosen pair of related parent keys.
public export
record L3R68ClosingRawDemand
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 initial, endL, endR : SystemState name key value world error}
  {0 tapeL : Transitions initial endL} {0 tapeR : Transitions initial endR}
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR)
  (0 proposed : L3R37ProposedInput inputs) where
  constructor MkL3R68ClosingRawDemand
  0 rawFromLeft : (actor : name) -> (stamp : RegistrationGeneration name) ->
    (current : lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp) ->
    (cell : Fiber name key value world error) -> (found : lookupFiber @{nameEq} actor (registry endL) = Just cell) ->
    (parent : name) -> (owned : fiberParent cell = ChildOf parent) ->
    (ordinary : Not (VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL)) ->
    L3R68AtClosingRaw (l3r67SelectLeftBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary)
      (\observedL, observedR => renameForward (currentNameBijection (endpointRenaming inputs)) observedL = observedR)
  0 rawFromRight : (actor : name) -> (stamp : RegistrationGeneration name) ->
    (current : lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp) ->
    (cell : Fiber name key value world error) -> (found : lookupFiber @{nameEq} actor (registry endR) = Just cell) ->
    (parent : name) -> (owned : fiberParent cell = ChildOf parent) ->
    (ordinary : Not (VestigialEndpointGeneration name key world error value nameEq keyEq
      (rightFinalGenerations (generatedRegistrationTree inputs))
      (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR)) ->
    L3R68AtClosingRaw (l3r67SelectRightBirths inputs (exactBirths proposed) actor stamp current cell found parent owned ordinary)
      (\observedL, observedR => renameBackward (currentNameBijection (endpointRenaming inputs)) observedR = observedL)
