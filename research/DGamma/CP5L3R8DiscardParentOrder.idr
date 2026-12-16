module DGamma.CP5L3R8DiscardParentOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R5LocatedYield
import DGamma.CP5L3R6PrefixParentCurrentStamp
import DGamma.CP5L3R6ScannerClosingMetadata
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R6YieldParentPrefixBirth
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Strict physical descent to the stamped yielding generation for ANY
||| original classified discard, even if neither fiber survives to the end.
export
0 l3r8DiscardParentOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq tape) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq tape) ->
  {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  (origin : L3R6ScannerDiscardOrigin name key world error value nameEq tape Z tape stamp) ->
  LT (generationBirthOrdinal (activationParentGeneration (discardActivation origin)))
    (generationBirthOrdinal stamp)
l3r8DiscardParentOrder {name} {key} {world} {error} {value}
  nameEq keyEq protocol tape premises unique {stamp} closed origin =
  replace {p = LT (generationBirthOrdinal (activationParentGeneration (discardActivation origin)))}
    (cong generationBirthOrdinal (deletedOccurrenceGeneration closed))
    (snd (l3r6PrefixParentCurrentStamp nameEq keyEq
      (beforeRegistration (deletedOccurrence closed))
      (MoreTransitions (registrationTransition (deletedOccurrence closed)) (afterRegistration (deletedOccurrence closed)))
      (registrationDecomposition (deletedOccurrence closed)) unique (deletedParent closed)
      (fiberParent (parentFiberAtYield observed)) (fiberComponent (parentFiberAtYield observed))
      (l3r6YieldParentPrefixBirth nameEq keyEq (deletedOccurrence closed) observed
        (replayAligned (chainReplayCapital premises)) (replayInitialEmpty (chainReplayCapital premises)))
      (activationParentGeneration (discardActivation origin))
      (replace {p = \parent => CurrentGenerationBirth name key world error value tape parent
        (activationParentGeneration (discardActivation origin))}
        (cong fst (l3r6ScannerClosingMetadata nameEq keyEq tape stamp unique origin closed))
        (discardParentBirth origin))))
  where
    0 observed : ParentRegistrationYield protocol nameEq (deletedParent closed) (deletedComponent closed)
      (registrationBefore (deletedOccurrence closed))
    observed = l3r5LocatedYield protocol nameEq (deletedOccurrence closed) (replayProvenance (chainReplayCapital premises))
