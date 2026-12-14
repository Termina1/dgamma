module DGamma.CP5L3R8GlobalDiscardParentStep

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R8DiscardCut
import DGamma.CP5L3R8DiscardParentCoordinate
import DGamma.CP5L3R8EndpointClosingMetadata
import DGamma.CP5L3R8GlobalChildParentControl
import DGamma.CP5L3R8PairedDiscardControl
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A global endpoint solution forces the two earlier parents to be present
||| and paired at their own coordinates. No assertion about their matching
||| is made by the two historical discards alone.
export
0 l3r8GlobalDiscardParentStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  {mapping : RegistrationGenerationBijection name} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  (renaming : NameBijection name) ->
  (premisesL : CanonicalizationPremises name key world error value protocol nameEq keyEq left) ->
  (premisesR : CanonicalizationPremises name key world error value protocol nameEq keyEq right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 controls : (actor : name) -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq registrations renaming actor) ->
  {stampL, stampR : RegistrationGeneration name} ->
  (cutL : L3R8DiscardCut name key world error value nameEq left stampL) ->
  (cutR : L3R8DiscardCut name key world error value nameEq right stampR) ->
  L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd renaming stampL stampR ->
  L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd renaming
    (activationParentGeneration (discardActivation (cutOrigin cutL)))
    (activationParentGeneration (discardActivation (cutOrigin cutR)))
l3r8GlobalDiscardParentStep {name} {key} {world} {error} {value} nameEq keyEq {leftEnd} {rightEnd}
  left right renaming premisesL premisesR uniqueL uniqueR controls {stampL} {stampR} cutL cutR child =
  case l3r8GlobalChildParentControl renaming
    (replayParentRanksIncrease (chainReplayCapital premisesL)) (replayParentRanksIncrease (chainReplayCapital premisesR))
    controls (generationName stampL) (deletedParent (cutClosing cutL)) (deletedParent (cutClosing cutR))
    (pairedDiscardLeft child) (pairedDiscardRight child) (pairedDiscardLeftFound child)
    (trans (cong rightLookup (pairedDiscardCoordinate child)) (pairedDiscardRightFound child))
    (cong fst (l3r8EndpointClosingMetadata nameEq keyEq left premisesL uniqueL (cutClosing cutL)
      (pairedDiscardLeft child) (pairedDiscardLeftFound child)))
    (cong fst (l3r8EndpointClosingMetadata nameEq keyEq right premisesR uniqueR (cutClosing cutR)
      (pairedDiscardRight child) (pairedDiscardRightFound child))) (pairedDiscardRelation child) of
    (lhs ** rhs ** (paired, related)) => MkL3R8PairedDiscardControl (parentFiber lhs) (parentFiber rhs)
      (trans (cong leftLookup leftCoordinate) (parentFound lhs))
      (trans (cong rightLookup rightCoordinate) (parentFound rhs))
      (trans (cong (renameForward renaming) leftCoordinate) (trans paired (sym rightCoordinate))) related
  where
    leftLookup : name -> Maybe (Fiber name key value world error)
    leftLookup actor = lookupFiber @{nameEq} actor (registry leftEnd)

    rightLookup : name -> Maybe (Fiber name key value world error)
    rightLookup actor = lookupFiber @{nameEq} actor (registry rightEnd)

    0 leftCoordinate : generationName (activationParentGeneration (discardActivation (cutOrigin cutL))) = deletedParent (cutClosing cutL)
    leftCoordinate = l3r8DiscardParentCoordinate nameEq keyEq left uniqueL cutL

    0 rightCoordinate : generationName (activationParentGeneration (discardActivation (cutOrigin cutR))) = deletedParent (cutClosing cutR)
    rightCoordinate = l3r8DiscardParentCoordinate nameEq keyEq right uniqueR cutR
