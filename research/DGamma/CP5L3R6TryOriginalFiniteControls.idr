module DGamma.CP5L3R6TryOriginalFiniteControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R5OriginalReadback
import DGamma.CP5L3R6CheckedFiniteRows
import DGamma.CP5L3R6CompleteRegistryControls
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A finite scan on the two actual source registries. A genuine No row
||| yields Just No; a still-unresolved row stops with Nothing. Successful
||| scans assemble the complete unmodified endpoint relation.
export
0 l3r6TryOriginalFiniteControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  L3R5OriginalReadback name key world error value nameEq keyEq inputs leftCapital rightCapital ->
  (0 checkRow : (actor : name) ->
    Maybe (Either (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
    (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs))))) ->
  Maybe (Dec (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
l3r6TryOriginalFiniteControls {name} {key} {world} {error} {value}
  {nameEq} {keyEq} {leftFinal} {rightFinal} {inputs} readback checkRow =
  case l3r6CheckedFiniteRows (bindingKeys (bindings (registry leftFinal))) seenRow of
    Right Nothing => Nothing
    Right (Just invalid) => Just (No invalid)
    Left leftRows =>
      case l3r6CheckedFiniteRows (bindingKeys (bindings (registry rightFinal)))
        (\actor => seenRow (renameBackward (expectedBridgeBijection inputs) actor)) of
        Right Nothing => Nothing
        Right (Just invalid) => Just (No invalid)
        Left rightRows => Just (Yes (MkSystemEquivalentByRenamingModuloVestigial
          (originalAmbientExact readback) (originalTableExact readback)
          (l3r6CompleteRegistryControls nameEq keyEq (generatedRegistrationTree inputs)
            (expectedBridgeBijection inputs) leftRows rightRows)))
  where
    0 seenRow : (actor : name) -> Either
      (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
      (Maybe (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs))))
    seenRow actor = case checkRow actor of
      Nothing => Right Nothing
      Just (Left yes) => Left yes
      Just (Right no) => Right (Just no)
