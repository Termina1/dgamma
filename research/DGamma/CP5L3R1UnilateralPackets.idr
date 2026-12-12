module DGamma.CP5L3R1UnilateralPackets

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R1BridgeDomain
import DGamma.CP5L3R1UnilateralDomain
import DGamma.CP5L3R1CurrentWithdrawal
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| At an actual unilateral withdrawal, compare ORIGINAL control fibers on
||| exactly the fixed endpoint name map. The two functions are only for their
||| respective membership cells; no claim about the both-present residue.
export
0 l3r1UnilateralEndpointDisposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal, replayedFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {sameInputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {replayedTrace : Transitions initial replayedFinal} ->
  {occurrences : ActionRegistrationReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) replayedTrace} ->
  (replay : RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) replayedFinal) ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    left right sameInputs leftCapital replayedTrace occurrences rightCapital) ->
  (selected : name) ->
  ((Elem selected (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))) ->
    Not (Elem (renameForward (expectedBridgeBijection sameInputs) selected)
      (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
    EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) selected),
   (Not (Elem selected (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
    Elem (renameForward (expectedBridgeBijection sameInputs) selected)
      (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital))) ->
    EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) selected))
l3r1UnilateralEndpointDisposition {name} {key} {world} {error} {value} {nameEq} {keyEq}
  {initial} {leftFinal} {rightFinal} {left} {right} {sameInputs} {leftCapital} {rightCapital}
  replay bridge selected = (onlyLeft, onlyRight)
  where
    0 missingOriginal : {original, canonical : Maybe (Fiber name key value world error)} ->
      canonical = Nothing -> FiberControlMaybeRelated original canonical -> original = Nothing
    missingOriginal {original} missing related =
      absence (replace {p = \state => FiberControlMaybeRelated original state} missing related)
      where
        0 absence : {observed : Maybe (Fiber name key value world error)} ->
          FiberControlMaybeRelated observed
            (the (Maybe (Fiber name key value world error)) Nothing) -> observed = Nothing
        absence NoControlFibers = Refl

    0 bothMissing : {a, b : Maybe (Fiber name key value world error)} ->
      (renaming : NameBijection name) -> a = Nothing -> b = Nothing -> MaybeFiberRelatedBy renaming a b
    bothMissing _ Refl Refl = RenamedAbsent

    0 fromLeftObservation :
      WithdrawnNameResult nameEq selected leftFinal (canonicalFinal (canonicalSchedule leftCapital)) ->
      lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
        @{nameEq} (renameForward (expectedBridgeBijection sameInputs) selected) (registry rightFinal) = Nothing ->
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) selected
    fromLeftObservation (NameAlreadyAbsent absent _) otherMissing =
      MkEndpointFiberRelatedModuloVestigial (Left (bothMissing (expectedBridgeBijection sameInputs) absent otherMissing))
    fromLeftObservation (VestigialNameWithdrawn fiber found _ _ _ _) otherMissing =
      MkEndpointFiberRelatedModuloVestigial (Right (Left
        (l3r1PresentLeftAtMissingRight name key world error value nameEq keyEq left right sameInputs
          (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
          (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
          (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital)))
          selected fiber found otherMissing, otherMissing)))

    0 fromRightObservation :
      WithdrawnNameResult nameEq (renameForward (expectedBridgeBijection sameInputs) selected)
        rightFinal (canonicalFinal (canonicalSchedule rightCapital)) ->
      lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
        @{nameEq} selected (registry leftFinal) = Nothing ->
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) selected
    fromRightObservation (NameAlreadyAbsent absent _) otherMissing =
      MkEndpointFiberRelatedModuloVestigial (Left (bothMissing (expectedBridgeBijection sameInputs) otherMissing absent))
    fromRightObservation (VestigialNameWithdrawn fiber found _ _ _ _) otherMissing =
      MkEndpointFiberRelatedModuloVestigial (Right (Right (Left
        (otherMissing, l3r1PresentRightAtMissingLeft name key world error value nameEq keyEq left right sameInputs
          (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
          (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
          (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital)))
          selected fiber found otherMissing))))

    0 onlyLeft : Elem selected (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))) ->
      Not (Elem (renameForward (expectedBridgeBijection sameInputs) selected)
        (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) selected
    onlyLeft withdrawn outside = fromLeftObservation
      (endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule leftCapital)) selected withdrawn)
      (l3r1LeftOnlyOppositeMissing {sameInputs} {leftCapital} {rightCapital} replay bridge selected withdrawn outside)

    0 onlyRight : Not (Elem selected (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
      Elem (renameForward (expectedBridgeBijection sameInputs) selected)
        (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital))) ->
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) selected
    onlyRight outside withdrawn = fromRightObservation
      (endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule rightCapital))
        (renameForward (expectedBridgeBijection sameInputs) selected) withdrawn)
      (missingOriginal
        (l3r1ReplayBridgeMissingBackward {sameInputs} {leftCapital} {rightCapital} replay bridge selected
          (endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule rightCapital))
            (renameForward (expectedBridgeBijection sameInputs) selected) withdrawn))
        (endpointControlsOutside (canonicalEndpoint (canonicalSchedule leftCapital)) selected outside))
