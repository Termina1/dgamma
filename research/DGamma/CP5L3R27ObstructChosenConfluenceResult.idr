module DGamma.CP5L3R27ObstructChosenConfluenceResult

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R19ChosenConfluenceResult
import DGamma.CP5L3R27BackwardFiniteObstruction
import DGamma.CP5L3R27FiniteRowExclusion
import DGamma.CP5L3R27ForwardFiniteObstruction
import DGamma.Metatheory
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift either oriented finite obstruction to the research CP3 result
||| at these same inputs. A9 remains an extra hypothesis at this seam;
||| this is not a refutation of an unconditional theorem obligation.
public export
0 l3r27ObstructChosenConfluenceResult :
  {name, key, world, error, observed : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (observe : Component key value world error -> observed) ->
  Either
    (actor : name ** row : L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
      (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL actor **
      (Not (VestigialEndpointGeneration name key world error value nameEq keyEq
        (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor finalL),
       All (\entry => L3R27FiniteRowExclusion nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
         (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR entry observe (observe (fiberComponent (cell row))))
         (rightFinalGenerations (generatedRegistrationTree inputs))))
    (actor : name ** row : L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
      (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR actor **
      (Not (VestigialEndpointGeneration name key world error value nameEq keyEq
        (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor finalR),
       All (\entry => L3R27FiniteRowExclusion nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
         (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL entry observe (observe (fiberComponent (cell row))))
         (leftFinalGenerations (generatedRegistrationTree inputs)))) ->
  Not (L3R19ChosenConfluenceResult name key world error value protocol nameEq keyEq inputs)
l3r27ObstructChosenConfluenceResult inputs a9 alignedL alignedR observe (Left (actor ** row ** (rejects, excluded))) result =
  l3r27ForwardFiniteObstruction inputs a9 alignedL alignedR actor row rejects observe excluded (chosenControl result)
l3r27ObstructChosenConfluenceResult inputs a9 alignedL alignedR observe (Right (actor ** row ** (rejects, excluded))) result =
  l3r27BackwardFiniteObstruction inputs a9 alignedL alignedR actor row rejects observe excluded (chosenControl result)
