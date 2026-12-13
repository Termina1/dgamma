module DGamma.CP5L3R5ChildForcesParentCurrent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R4ChildExcludesVestigial
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| For a current parent with an observed child, the accepted map must
||| return a current stamp at the fixed raw image. It cannot discard it.
export
0 l3r5ChildForcesParentCurrent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (parent, child : name) -> (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry leftFinal) = Just fiber) ->
  (0 owned : fiberParent fiber = ChildOf parent) ->
  (stamp : RegistrationGeneration name) ->
  (0 current : lookupCurrentGeneration @{nameEq} parent (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp) ->
  (image : RegistrationGeneration name **
    (generationForward (generatedGenerationBijection inputs) stamp = image,
     lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) parent)
       (rightFinalGenerations (generatedRegistrationTree inputs)) = Just image))
l3r5ChildForcesParentCurrent {nameEq} {keyEq} inputs parent child fiber found owned stamp current =
  case leftCurrentGenerationMapped (endpointRenaming inputs) parent stamp current of
    Left vestigial => void (l3r4ChildExcludesVestigial nameEq keyEq parent child fiber found owned vestigial)
    Right mapped => mapped
