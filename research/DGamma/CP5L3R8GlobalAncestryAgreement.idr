module DGamma.CP5L3R8GlobalAncestryAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R5FiberRelationMetadata
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R8AncestryAgreement
import DGamma.CP5L3R8DiscardAncestry
import DGamma.CP5L3R8DiscardCut
import DGamma.CP5L3R8EndpointClosingMetadata
import DGamma.CP5L3R8GlobalDiscardParentStep
import DGamma.CP5L3R8PairedDiscardControl
import DGamma.CP5L3R8PairedParentStamp
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Necessity, not a row producer: all-name endpoint controls force agreement
||| throughout the authentic ancestry. This proof visits the actual parent
||| rows one by one, so even disagreement deeper than the starting cell can
||| exclude the claimed GLOBAL fixed-map result.
export
0 l3r8GlobalAncestryAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (premisesL : CanonicalizationPremises name key world error value protocol nameEq keyEq left) ->
  (premisesR : CanonicalizationPremises name key world error value protocol nameEq keyEq right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (0 controls : (actor : name) -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor) ->
  {stampL, stampR : RegistrationGeneration name} ->
  (tree : L3R8DiscardAncestry name key world error value nameEq left right (generatedGenerationBijection inputs) stampL stampR) ->
  L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd (expectedBridgeBijection inputs) stampL stampR ->
  L3R8AncestryAgreement tree
l3r8GlobalAncestryAgreement {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftEnd} {rightEnd} {left} {right}
  inputs premisesL premisesR uniqueL uniqueR controls = walk
  where
    0 atCut : {stampL, stampR : RegistrationGeneration name} ->
      (cutL : L3R8DiscardCut name key world error value nameEq left stampL) ->
      (cutR : L3R8DiscardCut name key world error value nameEq right stampR) ->
      L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd (expectedBridgeBijection inputs) stampL stampR ->
      ( deletedComponent (cutClosing cutL) = deletedComponent (cutClosing cutR),
        generationForward (generatedGenerationBijection inputs) (activationParentGeneration (discardActivation (cutOrigin cutL))) =
          activationParentGeneration (discardActivation (cutOrigin cutR)),
        L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd (expectedBridgeBijection inputs)
          (activationParentGeneration (discardActivation (cutOrigin cutL))) (activationParentGeneration (discardActivation (cutOrigin cutR))))
    atCut cutL cutR pair = finish (l3r8GlobalDiscardParentStep nameEq keyEq left right
      (expectedBridgeBijection inputs) premisesL premisesR uniqueL uniqueR controls cutL cutR pair)
      where
        0 finish : L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd (expectedBridgeBijection inputs)
          (activationParentGeneration (discardActivation (cutOrigin cutL))) (activationParentGeneration (discardActivation (cutOrigin cutR))) ->
          ( deletedComponent (cutClosing cutL) = deletedComponent (cutClosing cutR),
            generationForward (generatedGenerationBijection inputs) (activationParentGeneration (discardActivation (cutOrigin cutL))) =
              activationParentGeneration (discardActivation (cutOrigin cutR)),
            L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd (expectedBridgeBijection inputs)
              (activationParentGeneration (discardActivation (cutOrigin cutL))) (activationParentGeneration (discardActivation (cutOrigin cutR))))
        finish parent =
          ( trans (sym (cong snd (l3r8EndpointClosingMetadata nameEq keyEq left premisesL uniqueL (cutClosing cutL)
                (pairedDiscardLeft pair) (pairedDiscardLeftFound pair))))
              (trans (fst (l3r5FiberRelationMetadata (pairedDiscardRelation pair)))
                (cong snd (l3r8EndpointClosingMetadata nameEq keyEq right premisesR uniqueR (cutClosing cutR)
                  (pairedDiscardRight pair) (pairedDiscardRightFound pair)))),
            l3r8PairedParentStamp inputs premisesL premisesR uniqueL uniqueR cutL cutR pair parent, parent)

    0 walk : {stampL, stampR : RegistrationGeneration name} ->
      (node : L3R8DiscardAncestry name key world error value nameEq left right (generatedGenerationBijection inputs) stampL stampR) ->
      L3R8PairedDiscardControl name key world error value nameEq leftEnd rightEnd (expectedBridgeBijection inputs) stampL stampR ->
      L3R8AncestryAgreement node
    walk (L3R8ReachedBirthComparison cutL cutR _) pair = case atCut cutL cutR pair of
      (sameComponent, sameStamp, _) => (sameComponent, sameStamp)
    walk (L3R8DescendBothDiscards cutL cutR _ earlier) pair = case atCut cutL cutR pair of
      (sameComponent, sameStamp, next) => (sameComponent, sameStamp, walk earlier next)
