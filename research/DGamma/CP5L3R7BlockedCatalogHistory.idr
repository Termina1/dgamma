module DGamma.CP5L3R7BlockedCatalogHistory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5BlockedClosingYield
import DGamma.CP5L3R6BlockedControlReadsClosedAgreement
import DGamma.CP5L3R6BlockedDiscardOrigins
import DGamma.CP5L3R6BlockedFromClosedCatalogBirths
import DGamma.CP5L3R6CatalogImagePreservesYieldRank
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7BlockedParentHistory
import DGamma.CP5L3R7SharedProgramTagPositions
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Fin
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Refine the exact blocked row from the authentic native parent comparison.
||| A common actual tag constructs the original fixed-map row. A parent-stamp
||| mismatch or unequal actual child ranks excludes it. The two unchanged
||| residues are now data: earlier parental discard arms, or equal child
||| ranks with distinct declared positions/tags in the SAME parent program.
||| Distinct program positions alone do NOT imply different catalog images.
export
0 l3r7BlockedCatalogHistory :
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
    ((event : RegistrationEvent name key world error value **
      birth : ScannedRegistrationBirth name key world error value Z left event **
      (activationParentGeneration (discardActivation (fst (l3r6BlockedDiscardOrigins cell))) = eventChildGeneration event,
       DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth)))),
     (event : RegistrationEvent name key world error value **
      birth : ScannedRegistrationBirth name key world error value Z right event **
      (activationParentGeneration (discardActivation (snd (l3r6BlockedDiscardOrigins cell))) = eventChildGeneration event,
       DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth)))))
    (Either
      (Dec (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
        (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor))
      (p : Fin (length (componentProgram (fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell)))))) **
       q : Fin (length (componentProgram (fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell)))))) **
       ( registrationYieldTag (index' (componentProgram (fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))))) p) =
           Just (yieldTag (fst (l3r5BlockedClosingYield cell))),
         registrationYieldTag (index' (componentProgram (fiberComponent (parentFiberAtYield (fst (l3r5BlockedClosingYield cell))))) q) =
           Just (yieldTag (snd (l3r5BlockedClosingYield cell))),
         Not (p = q), Not (yieldTag (fst (l3r5BlockedClosingYield cell)) = yieldTag (snd (l3r5BlockedClosingYield cell))),
         childRegistrationRank (fst (l3r5BlockedClosingYield cell)) = childRegistrationRank (snd (l3r5BlockedClosingYield cell)))))
l3r7BlockedCatalogHistory {nameEq} {protocol} uniqueL uniqueR cell =
  case l3r7BlockedParentHistory uniqueL uniqueR cell of
    Left earlier => Left earlier
    Right (Left refutes) => Right (Left (No refutes))
    Right (Right (paired, parentProgram)) =>
      case decEq @{the (DecEq Nat) %search} (yieldTag (fst (l3r5BlockedClosingYield cell)))
        (yieldTag (snd (l3r5BlockedClosingYield cell))) of
        Yes same => Right (Left (Yes (l3r6BlockedFromClosedCatalogBirths uniqueL uniqueR cell paired
          (cong (registrationCatalog protocol) same))))
        No differentTag =>
          case decEq @{the (DecEq Nat) %search} (childRegistrationRank (fst (l3r5BlockedClosingYield cell)))
            (childRegistrationRank (snd (l3r5BlockedClosingYield cell))) of
            No differentRank => Right (Left (No (\row => differentRank
              (l3r6CatalogImagePreservesYieldRank protocol nameEq (fst (l3r5BlockedClosingYield cell))
                (snd (l3r5BlockedClosingYield cell)) (snd (l3r6BlockedControlReadsClosedAgreement uniqueL uniqueR cell row))))))
            Yes sameRank =>
              case l3r7SharedProgramTagPositions (fst (l3r5BlockedClosingYield cell))
                (snd (l3r5BlockedClosingYield cell)) parentProgram differentTag of
                (p ** q ** (leftAt, rightAt, distinct)) =>
                  Right (Right (p ** q ** (leftAt, rightAt, distinct, differentTag, sameRank)))
