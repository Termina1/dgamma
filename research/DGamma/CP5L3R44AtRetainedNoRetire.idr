module DGamma.CP5L3R44AtRetainedNoRetire

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22ProjectPairedScan
import DGamma.CP5L3R26ClosingCutDiscardMember
import DGamma.CP5L3R39ClosingParentCase
import DGamma.CP5L3R43PairedParentReadback
import DGamma.CP5L3R43ParentAtBirth
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R43RetireAtStamp
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Specialize portable parent readback to a trace with no left discards.
||| The both-closing arm would put a real stamped birth in that empty list.
||| Empty Retire domains discharge the two implications without reading
||| endpoint bits or using R36's A9-based retirement application.
public export
0 l3r44AtRetainedNoRetire :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  leftDeletedGenerations (generatedRegistrationTree inputs) = [] ->
  ((stamp : RegistrationGeneration name) -> Not (L3R43RetireAtStamp nameEq tapeL stamp)) ->
  ((stamp : RegistrationGeneration name) -> Not (L3R43RetireAtStamp nameEq tapeR stamp)) ->
  {actorL, actorR, parentL, parentR : name} -> {component : Component key value world error} ->
  (bornL : LocatedGeneratedRegistration actorL parentL component tapeL) ->
  (bornR : LocatedGeneratedRegistration actorR parentR component tapeR) ->
  lookupCurrentGeneration @{nameEq} actorL (leftFinalGenerations (generatedRegistrationTree inputs)) = Just (registrationGeneration bornL) ->
  lookupCurrentGeneration @{nameEq} actorR (rightFinalGenerations (generatedRegistrationTree inputs)) = Just (registrationGeneration bornR) ->
  generationForward (generatedGenerationBijection inputs) (registrationGeneration bornL) = registrationGeneration bornR ->
  L3R43PortableStaticCriterion inputs actorL actorR
l3r44AtRetainedNoRetire inputs alignedL alignedR noDiscard emptyL emptyR
    {actorL} {parentL} {parentR} {component} bornL bornR liveL liveR image =
  case l3r22ProjectPairedScan (generationTraceCorrespondence (generatedRegistrationTree inputs)) of
    scans => case l3r43PairedParentReadback (endpointRenaming inputs) scans alignedL alignedR bornL bornR liveL liveR image of
      (readL ** readR ** Left parentImage) => MkL3R43PortableStaticCriterion component parentL parentR
        bornL bornR liveL liveR image readL readR parentImage
        (\packet => void (emptyL (registrationGeneration bornL) packet))
        (\packet => void (emptyR (registrationGeneration bornR) packet))
      (_ ** _ ** Right closing) => void (uninhabited
        (replace {p = \discarded => Elem (MkRegistrationGeneration actorL (registrationOrdinal bornL)) discarded}
          noDiscard (l3r26ClosingCutDiscardMember (nativeLeft scans) (closingL closing))))
