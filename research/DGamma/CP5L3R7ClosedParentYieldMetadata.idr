module DGamma.CP5L3R7ClosedParentYieldMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R6ScannerClosingMetadata
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R6YieldParentPrefixBirth
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Glue two ORIGINAL points: the Insert of the scanner's stamped parent and
||| the exact Reloading parent cell read by registration provenance. Source
||| insertion uniqueness and the native prefix, not any catalog injectivity,
||| identify their parent role and component metadata.
export
0 l3r7ClosedParentYieldMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq tape) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq tape) ->
  {stamp : RegistrationGeneration name} ->
  (origin : L3R6ScannerDiscardOrigin name key world error value nameEq tape Z tape stamp) ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  (yielded : ParentRegistrationYield protocol nameEq (deletedParent closed) (deletedComponent closed)
    (registrationBefore (deletedOccurrence closed))) ->
  (currentBirthParent (discardParentBirth origin), currentBirthComponent (discardParentBirth origin)) =
    (fiberParent (parentFiberAtYield yielded), fiberComponent (parentFiberAtYield yielded))
l3r7ClosedParentYieldMetadata {name} {key} {world} {error} {value}
  nameEq keyEq protocol tape premises unique {stamp} origin closed yielded =
  uniqueRawBirthMetadata name key world error value nameEq keyEq tape unique (deletedParent closed)
    (currentBirthParent (discardParentBirth origin)) (fiberParent (parentFiberAtYield yielded))
    (currentBirthComponent (discardParentBirth origin)) (fiberComponent (parentFiberAtYield yielded))
    (replace {p = \actor => LocatedActionOccurrence
      (OInsert actor (currentBirthParent (discardParentBirth origin)) (currentBirthComponent (discardParentBirth origin))) tape}
      (cong fst (l3r6ScannerClosingMetadata nameEq keyEq tape stamp unique origin closed))
      (currentLocatedBirth (discardParentBirth origin)))
    (replace {p = LocatedActionOccurrence (OInsert (deletedParent closed)
      (fiberParent (parentFiberAtYield yielded)) (fiberComponent (parentFiberAtYield yielded)))}
      (registrationDecomposition (deletedOccurrence closed))
      (beforeCutOccurrence name key world error value (beforeRegistration (deletedOccurrence closed))
        (MoreTransitions (registrationTransition (deletedOccurrence closed)) (afterRegistration (deletedOccurrence closed)))
        (OInsert (deletedParent closed) (fiberParent (parentFiberAtYield yielded)) (fiberComponent (parentFiberAtYield yielded)))
        (l3r6YieldParentPrefixBirth nameEq keyEq (deletedOccurrence closed) yielded
          (replayAligned (chainReplayCapital premises)) (replayInitialEmpty (chainReplayCapital premises)))))
