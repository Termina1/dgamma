module DGamma.CP5L3R44AtExactBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37BackwardBirthCoordinate
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37ForwardBirthCoordinate
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R43PortableStaticDemand
import Decidable.Equality

%default total
%unbound_implicits off

||| Apply a portable packet consumer at the two original ordinary query
||| domains. In the backward arm orient the same pair left-to-right using
||| the historical and raw inverses, without demanding the peer be ordinary.
public export
0 l3r44AtExactBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  L3R37BilateralBirths inputs ->
  ({actorL, actorR, parentL, parentR : name} -> {component : Component key value world error} ->
    (bornL : LocatedGeneratedRegistration actorL parentL component tapeL) ->
    (bornR : LocatedGeneratedRegistration actorR parentR component tapeR) ->
    lookupCurrentGeneration @{nameEq} actorL (leftFinalGenerations (generatedRegistrationTree inputs)) = Just (registrationGeneration bornL) ->
    lookupCurrentGeneration @{nameEq} actorR (rightFinalGenerations (generatedRegistrationTree inputs)) = Just (registrationGeneration bornR) ->
    generationForward (generatedGenerationBijection inputs) (registrationGeneration bornL) = registrationGeneration bornR ->
    renameForward (currentNameBijection (endpointRenaming inputs)) actorL = actorR ->
    L3R43PortableStaticCriterion inputs actorL actorR) ->
  L3R43PortableStaticDemand inputs
l3r44AtExactBirths inputs births consume = MkL3R43PortableStaticDemand
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    case birthsToRight births actor stamp current cell found parent owned ordinary of
      pair => consume (sourceInsertion pair) (peerInsertion pair)
        (trans current (cong Just (sourceInsertionStamp pair))) (peerInsertionCurrent pair)
        (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym (sourceInsertionStamp pair)))
          (l3r37ForwardBirthCoordinate inputs actor stamp current ordinary pair)) Refl)
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    case birthsToLeft births actor stamp current cell found parent owned ordinary of
      pair => consume (peerInsertion pair) (sourceInsertion pair) (peerInsertionCurrent pair)
        (trans current (cong Just (sourceInsertionStamp pair)))
        (trans (cong (generationForward (generatedGenerationBijection inputs))
          (sym (l3r37BackwardBirthCoordinate inputs actor stamp current ordinary pair)))
          (trans (generationRightInverse (generatedGenerationBijection inputs) stamp) (sourceInsertionStamp pair)))
        (renameRightInverse (currentNameBijection (endpointRenaming inputs)) actor))
