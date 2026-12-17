module DGamma.CP5L3R8EarlierParentProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R5LocatedYield
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7ClosedParentYieldMetadata
import DGamma.CP5L3R8AncestryAgreement
import DGamma.CP5L3R8CompareActualCatalogOutputs
import DGamma.CP5L3R8CurrentClosingMetadata
import DGamma.CP5L3R8DiscardAncestry
import DGamma.CP5L3R8DiscardCut
import DGamma.CP5L3R8GlobalBlockedEarlierAgreement
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift equality to the current yielding programs ONLY through the exact
||| earlier birth components. A match deeper in the walk is not enough.
||| If the earlier components differ, a global solution would contradict
||| their actual childful endpoint rows, as justified by control descent.
export
0 l3r8EarlierParentProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  L3R8DiscardAncestry name key world error value nameEq left right (generatedGenerationBijection inputs)
    (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell))))
    (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell)))) ->
  Either
    (Not (SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)))
    (Maybe (fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))) =
      fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell)))))
l3r8EarlierParentProgram {name} {key} {world} {error} {value} {nameEq} {keyEq} {protocol}
  {left} {right} {inputs} {leftCapital} {rightCapital} uniqueL uniqueR cell earlier =
  case earlier of
    L3R8ReachedBirthComparison cutL cutR decision => inspect cutL cutR (\endpoint => fst
      (l3r8GlobalBlockedEarlierAgreement uniqueL uniqueR cell (L3R8ReachedBirthComparison cutL cutR decision) endpoint))
    L3R8DescendBothDiscards cutL cutR decision tailTree => inspect cutL cutR (\endpoint => fst
      (l3r8GlobalBlockedEarlierAgreement uniqueL uniqueR cell (L3R8DescendBothDiscards cutL cutR decision tailTree) endpoint))
  where
    Global : Type
    Global = SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs)

    ParentProgram : Type
    ParentProgram = fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))) =
      fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell)))

    0 inspect :
      (cutL : L3R8DiscardCut name key world error value nameEq left
        (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell))))) ->
      (cutR : L3R8DiscardCut name key world error value nameEq right
        (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))))) ->
      (0 needed : Global -> deletedComponent (cutClosing cutL) = deletedComponent (cutClosing cutR)) ->
      Either (Not Global) (Maybe ParentProgram)
    inspect cutL cutR needed = finish
      (l3r5LocatedYield protocol nameEq (deletedOccurrence (cutClosing cutL)) (replayProvenance (chainReplayCapital (capitalPremises leftCapital))))
      (l3r5LocatedYield protocol nameEq (deletedOccurrence (cutClosing cutR)) (replayProvenance (chainReplayCapital (capitalPremises rightCapital))))
      where
        0 leftAtYield : deletedComponent (cutClosing cutL) = fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell)))
        leftAtYield = trans (sym (cong snd (l3r8CurrentClosingMetadata nameEq left
          (discardParentBirth (fst (l3r6BlockedDiscardOrigins cell))) (cutClosing cutL))))
          (cong snd (l3r7ClosedParentYieldMetadata nameEq keyEq protocol left (capitalPremises leftCapital) uniqueL
            (fst (l3r6BlockedDiscardOrigins cell)) (blockedLeftClosing cell) (fst (l3r5BlockedClosingYield cell))))

        0 rightAtYield : deletedComponent (cutClosing cutR) = fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell)))
        rightAtYield = trans (sym (cong snd (l3r8CurrentClosingMetadata nameEq right
          (discardParentBirth (snd (l3r6BlockedDiscardOrigins cell))) (cutClosing cutR))))
          (cong snd (l3r7ClosedParentYieldMetadata nameEq keyEq protocol right (capitalPremises rightCapital) uniqueR
            (snd (l3r6BlockedDiscardOrigins cell)) (blockedRightClosing cell) (snd (l3r5BlockedClosingYield cell))))

        0 finish : {pL, pR : name} -> {cL, cR : SystemState name key value world error} ->
          ParentRegistrationYield protocol nameEq pL (deletedComponent (cutClosing cutL)) cL ->
          ParentRegistrationYield protocol nameEq pR (deletedComponent (cutClosing cutR)) cR -> Either (Not Global) (Maybe ParentProgram)
        finish yieldedL yieldedR = case l3r8CompareActualCatalogOutputs keyEq protocol nameEq yieldedL yieldedR of
          Left (Yes same) => Right (Just (trans (sym leftAtYield) (trans
            (justInjective (trans (sym (catalogYieldsComponent yieldedL)) (trans same (catalogYieldsComponent yieldedR)))) rightAtYield)))
          Left (No distinct) => Left (\endpoint => distinct (trans (catalogYieldsComponent yieldedL)
            (trans (cong Just (needed endpoint)) (sym (catalogYieldsComponent yieldedR)))))
          Right _ => Right Nothing
