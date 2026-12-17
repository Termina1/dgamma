module DGamma.R246ControlScannerBilateral

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246ControlBirthReadback
import DGamma.R246ObservedCutScanner
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate the two actually computed *current* stamps at the matched
||| pre-control cuts. Both scanner observations are produced together;
||| target uniqueness is derived from the same finite history.
public export
0 r246ControlScannerBilateral :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (controlled : name) -> {action : Action name key value world error} ->
  (hit : LocatedActionOccurrence action target) ->
  R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain) controlled hit ->
  (oldStamp : RegistrationGeneration name ** newStamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} controlled (scanFinalLive (scanGenerations nameEq Z []
      (beforeActionOccurrence (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)))) = Just oldStamp,
     lookupCurrentGeneration @{nameEq} controlled (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just newStamp,
     generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)) oldStamp = newStamp,
     generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)) newStamp = oldStamp))
r246ControlScannerBilateral {name} {key} {world} {error} {value}
    protocol nameEq keyEq chain sourceBundle targetBundle unique controlled hit readback =
  case r246ObservedCutScanner protocol nameEq keyEq sourceBundle unique
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) controlled
    (controlOldRow readback) (controlOldFound readback) (controlOldBirth readback) of
    (oldStamp ** (oldScan, oldBirth)) =>
      case r246ObservedCutScanner protocol nameEq keyEq targetBundle
        (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq chain unique) hit controlled
        (controlNewRow readback) (controlNewFound readback) (controlNewBirth readback) of
        (newStamp ** (newScan, newBirth)) => (oldStamp ** newStamp ** (oldScan, newScan,
          trans (cong (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))) oldBirth)
            (trans (controlForward readback) (sym newBirth)),
          trans (cong (generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))) newBirth)
            (trans (controlBackward readback) (sym oldBirth))))
