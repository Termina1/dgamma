module DGamma.CP5L3R7BlockedRootHistory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R6BlockedControlReadsClosedAgreement
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7ClosedParentYieldMetadata
import DGamma.CP5L3R7ObserveClosedRootParents
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the two actual blocked discarded births, root history resolves the
||| parental generation question wherever at least one yielding parent is a
||| root. It yields the true PARENT runtime components at the two original
||| birth cuts, or excludes the required fixed-map row. BOTH-generated still
||| reports its exact native shape without equating metadata or child yields.
export
0 l3r7BlockedRootHistory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  Either
    (leftAncestor : name ** rightAncestor : name **
      ( fiberParent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))) = ChildOf leftAncestor,
        fiberParent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell))) = ChildOf rightAncestor))
    (Either
      (Not (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor))
      ( generationForward (generatedGenerationBijection inputs)
          (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell)))) =
          activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))),
        (fiberParent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))),
         fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell)))) =
        (fiberParent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell))),
         fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell))))))
l3r7BlockedRootHistory {nameEq} {keyEq} {protocol} {left} {right} {inputs} {leftCapital} {rightCapital}
  uniqueL uniqueR cell =
    case l3r7ObserveClosedRootParents (externalRootGenerationsCoupled inputs) uniqueL uniqueR
      (fst (l3r6BlockedDiscardOrigins cell)) (snd (l3r6BlockedDiscardOrigins cell)) of
      Left (leftAncestor ** rightAncestor ** (leftGenerated, rightGenerated)) =>
        Left (leftAncestor ** rightAncestor **
          (trans (sym (cong fst atLeft)) leftGenerated, trans (sym (cong fst atRight)) rightGenerated))
      Right (Left refutes) => Right (Left (\control =>
        refutes (fst (l3r6BlockedControlReadsClosedAgreement uniqueL uniqueR cell control))))
      Right (Right (matched, shape)) => Right (Right (matched, trans (sym atLeft) (trans shape atRight)))
  where
    0 atLeft :
      (currentBirthParent (discardParentBirth (fst (l3r6BlockedDiscardOrigins cell))),
       currentBirthComponent (discardParentBirth (fst (l3r6BlockedDiscardOrigins cell)))) =
      (fiberParent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))),
       fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))))
    atLeft = l3r7ClosedParentYieldMetadata nameEq keyEq protocol left (capitalPremises leftCapital) uniqueL
      (fst (l3r6BlockedDiscardOrigins cell)) (blockedLeftClosing cell) (fst (l3r5BlockedClosingYield cell))

    0 atRight :
      (currentBirthParent (discardParentBirth (snd (l3r6BlockedDiscardOrigins cell))),
       currentBirthComponent (discardParentBirth (snd (l3r6BlockedDiscardOrigins cell)))) =
      (fiberParent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell))),
       fiberComponent (parentFiberAtYield (snd (l3r5BlockedClosingYield cell))))
    atRight = l3r7ClosedParentYieldMetadata nameEq keyEq protocol right (capitalPremises rightCapital) uniqueR
      (snd (l3r6BlockedDiscardOrigins cell)) (blockedRightClosing cell) (snd (l3r5BlockedClosingYield cell))
