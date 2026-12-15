module DGamma.CP5L3R43PortableStaticDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticCriterion
import Decidable.Equality

%default total
%unbound_implicits off

||| Demand the portable original-tape criterion only when a query on either
||| side is present, generated, current, and not certified vestigial.
||| No global control-occurrence coverage is demanded by this record.
public export
record L3R43PortableStaticDemand
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {0 firstL, endL, firstR, endR : SystemState name key value world error}
  {0 tapeL : Transitions firstL endL} {0 tapeR : Transitions firstR endR}
  (0 inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) where
  constructor MkL3R43PortableStaticDemand
  0 portableFromLeft : (actor : name) -> (stamp : RegistrationGeneration name) ->
    lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
    (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cell ->
    (parent : name) -> fiberParent cell = ChildOf parent ->
    Not (VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
    L3R43PortableStaticCriterion inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
  0 portableFromRight : (actor : name) -> (stamp : RegistrationGeneration name) ->
    lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
    (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
    (parent : name) -> fiberParent cell = ChildOf parent ->
    Not (VestigialEndpointGeneration name key world error value nameEq keyEq
      (rightFinalGenerations (generatedRegistrationTree inputs))
      (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
    L3R43PortableStaticCriterion inputs (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) actor
