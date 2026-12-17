module DGamma.CP5L3R38VestigialResultAt

import DGamma.Calculus
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| The original result projection: the output tree at the supplied history,
||| then the endpoint relation at that very output tree and the supplied raw map.
public export
L3R38VestigialResultAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace) -> Type
L3R38VestigialResultAt {name} {key} {world} {error} {value}
  {nameEq} {keyEq} {leftTrace} {rightTrace} sameInputs =
    (registrations : RegistrationCorrespondenceByGeneration nameEq
        (generatedGenerationBijection sameInputs) leftTrace rightTrace **
      SystemEquivalentByRenamingModuloVestigial name key world error value
        nameEq keyEq registrations (currentNameBijection (endpointRenaming sameInputs)))
