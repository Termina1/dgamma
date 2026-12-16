module DGamma.CP5L3R27BackwardFiniteObstruction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R27BackwardClosingPeer
import DGamma.CP5L3R27FiniteRowExclusion
import DGamma.CP5L3R27NoFinitePeer
import DGamma.CP5L3R27ObservedClosingAt
import DGamma.CP5L3R27OrdinaryStaticFields
import DGamma.Metatheory
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| One non-vestigial closing row on the right suffices to refute a chosen
||| result when the actual finite left index admits no compatible row.
||| No condition about unused right rows is added.
public export
0 l3r27BackwardFiniteObstruction :
  {name, key, world, error, observed : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (actor : name) ->
  (row : L3R18ClosingRow nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR actor) ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs)) (rightDeletedGenerations (generatedRegistrationTree inputs)) actor finalR) ->
  (observe : Component key value world error -> observed) ->
  All (\entry => L3R27FiniteRowExclusion nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL entry observe (observe (fiberComponent (cell row))))
    (leftFinalGenerations (generatedRegistrationTree inputs)) ->
  Not (L3R18ChosenEndpoint nameEq keyEq inputs)
l3r27BackwardFiniteObstruction {nameEq} {finalL} inputs a9 alignedL alignedR actor row rejects observe excluded result =
  case l3r27BackwardClosingPeer inputs a9 alignedL alignedR result actor row rejects of
    (other ** ordinary) => l3r27NoFinitePeer {nameEq} {finalState = finalL}
      {live = leftFinalGenerations (generatedRegistrationTree inputs)}
      {deleted = leftDeletedGenerations (generatedRegistrationTree inputs)}
      {observe} {wanted = observe (fiberComponent (cell row))} excluded (renameBackward (chosen result) actor)
      (other ** cong observe (fst (l3r27OrdinaryStaticFields ordinary)))
