module DGamma.CP5L3R8EarlierDiscardOrigins

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R6AcceptedDiscardSides
import DGamma.CP5L3R6ScannerDiscardFromEmpty
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Recover two exact earlier-discard origins from the same accepted scan.
||| The classifications are independent; there is no paired-cell premise.
export
0 l3r8EarlierDiscardOrigins :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  (mapping : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  {stampL, stampR : RegistrationGeneration name} ->
  DeletedGenerationClassification name key world error value nameEq left stampL ->
  DeletedGenerationClassification name key world error value nameEq right stampR ->
  (L3R6ScannerDiscardOrigin name key world error value nameEq left Z left stampL,
   L3R6ScannerDiscardOrigin name key world error value nameEq right Z right stampR)
l3r8EarlierDiscardOrigins nameEq {left} {right} mapping registrations
  {stampL} {stampR} closedL closedR =
  case l3r6AcceptedDiscardSides (generationTraceCorrespondence registrations) of
    (leftScan, rightScan) =>
      (l3r6ScannerDiscardFromEmpty nameEq left leftScan stampL
        (deletedClassificationForcesLeftScannerDiscardSpike nameEq mapping
          (leftFinalIndex registrations) (rightFinalIndex registrations)
          (generationTraceCorrespondence registrations) stampL closedL),
       l3r6ScannerDiscardFromEmpty nameEq right rightScan stampR
        (deletedClassificationForcesRightScannerDiscardSpike nameEq mapping
          (leftFinalIndex registrations) (rightFinalIndex registrations)
          (generationTraceCorrespondence registrations) stampR closedR))
