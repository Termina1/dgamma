module DGamma.CP5L3R27ForwardFiniteObstruction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R27FiniteRowExclusion
import DGamma.CP5L3R27ForwardClosingPeer
import DGamma.CP5L3R27NoFinitePeer
import DGamma.CP5L3R27ObservedClosingAt
import DGamma.CP5L3R27OrdinaryStaticFields
import DGamma.Metatheory
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| One non-vestigial closing row on the left suffices to refute a chosen
||| result when the actual finite right index admits no compatible row.
||| The supplied observation only needs to respect exact equality (cong).
public export
0 l3r27ForwardFiniteObstruction :
  {name, key, world, error, observed : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (actor : name) ->
  (row : L3R18ClosingRow nameEq (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) finalL actor) ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs)) (leftDeletedGenerations (generatedRegistrationTree inputs)) actor finalL) ->
  (observe : Component key value world error -> observed) ->
  All (\entry => L3R27FiniteRowExclusion nameEq (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) finalR entry observe (observe (fiberComponent (cell row))))
    (rightFinalGenerations (generatedRegistrationTree inputs)) ->
  Not (L3R18ChosenEndpoint nameEq keyEq inputs)
l3r27ForwardFiniteObstruction {nameEq} {finalR} inputs a9 alignedL alignedR actor row rejects observe excluded result =
  case l3r27ForwardClosingPeer inputs a9 alignedL alignedR result actor row rejects of
    (other ** ordinary) => l3r27NoFinitePeer {nameEq} {finalState = finalR}
      {live = rightFinalGenerations (generatedRegistrationTree inputs)}
      {deleted = rightDeletedGenerations (generatedRegistrationTree inputs)}
      {observe} {wanted = observe (fiberComponent (cell row))} excluded (renameForward (chosen result) actor)
      (other ** cong observe (sym (fst (l3r27OrdinaryStaticFields ordinary))))
