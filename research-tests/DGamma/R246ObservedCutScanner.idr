module DGamma.R246ObservedCutScanner

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5UniqueRawNameInsertions
import Decidable.Equality

%default total
%unbound_implicits off

||| Scan the actual pre-control prefix, derive the current stamp from its
||| observed fiber, and identify that stamp with a typed birth on the whole
||| trace. The scan is computed; neither its lookup nor stamp is supplied.
public export
0 r246ObservedCutScanner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tape ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tape ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  (selected : name) -> (fiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected (registry (actionBeforeState hit)) = Just fiber ->
  (birth : LocatedActionOccurrence (OInsert selected (fiberParent fiber) (fiberComponent fiber)) tape) ->
  (stamp : RegistrationGeneration name **
    (lookupCurrentGeneration @{nameEq} selected (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just stamp,
     stamp = locatedRegistrationGeneration birth))
r246ObservedCutScanner {name} {key} {world} {error} {value} protocol nameEq keyEq {tape} bundle unique hit selected fiber found birth =
  observe (scanGenerations nameEq Z [] (beforeActionOccurrence hit))
  where
    0 observe : (scan : GenerationScanResult name key world error value nameEq Z [] (beforeActionOccurrence hit)) ->
      (stamp : RegistrationGeneration name **
        (lookupCurrentGeneration @{nameEq} selected (scanFinalLive scan) = Just stamp,
         stamp = locatedRegistrationGeneration birth))
    observe scan =
      case currentDomainFromEmptyScan name key world error value nameEq keyEq (beforeActionOccurrence hit)
        (scanFinalOrdinal scan) (scanFinalLive scan) (generationScan scan)
        (fst (alignedAppendSplit (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
          (replace {p = AlignedTransitions name key world error value nameEq keyEq}
            (sym (actionOccurrenceDecomposition hit)) (replayAligned bundle))))
        (replayInitialEmpty bundle) selected fiber found of
        (stamp ** scanned) => (stamp ** (scanned, stampAtBirth
          (currentBirthFromGenerationScan name key world error value nameEq (beforeActionOccurrence hit)
            (scanFinalOrdinal scan) (scanFinalLive scan) (generationScan scan) selected stamp scanned)))
      where
        0 stampAtBirth : {stamp : RegistrationGeneration name} ->
          CurrentGenerationBirth name key world error value (beforeActionOccurrence hit) selected stamp ->
          stamp = locatedRegistrationGeneration birth
        stampAtBirth authentication =
          case o19EmbedLocatedTagged tape NoTransitions (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
            (actionOccurrenceDecomposition hit) (currentLocatedBirth authentication) of
            (whole ** (absolute, _)) =>
              trans (currentBirthStampExact authentication)
                (cong (MkRegistrationGeneration selected)
                  (trans (sym absolute) (uniqueInsertionPosition unique selected (currentBirthParent authentication) (fiberParent fiber)
                    (currentBirthComponent authentication) (fiberComponent fiber) whole birth)))
