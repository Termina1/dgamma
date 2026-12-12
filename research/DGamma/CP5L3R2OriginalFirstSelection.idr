module DGamma.CP5L3R2OriginalFirstSelection

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryPlan
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5L3R1FirstDeletionChildless
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Identify the classified ORIGINAL generated insertion in the native
||| generation scan on that original tape. The actual row gives a scan entry;
||| equate the two stamps only after comparing their two located insertions
||| under this tape's raw-name uniqueness.
public export
0 l3r2ClassifiedPresentInOriginalScan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (original : Transitions initial finalState) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (actor : name) -> (ordinal : Nat) ->
  (classified : DeletedGenerationClassification name key world error value nameEq original
    (MkRegistrationGeneration actor ordinal)) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} actor (registry finalState) = Just fiber) ->
  Elem (actor, MkRegistrationGeneration actor ordinal) (scanFinalLive (scanGenerations nameEq 0 [] original))
l3r2ClassifiedPresentInOriginalScan {name} {key} {world} {error} {value} nameEq keyEq protocol
  original capital unique actor ordinal classified fiber found =
    case currentDomainFromEmptyScan name key world error value nameEq keyEq original
          (scanFinalOrdinal (scanGenerations nameEq 0 [] original))
          (scanFinalLive (scanGenerations nameEq 0 [] original))
          (generationScan (scanGenerations nameEq 0 [] original))
          (replayAligned (chainReplayCapital (capitalPremises capital)))
          (replayInitialEmpty (chainReplayCapital (capitalPremises capital))) actor fiber found of
      (current ** currentAt) =>
        currentGenerationEntryFromLookup nameEq actor (MkRegistrationGeneration actor ordinal)
          (scanFinalLive (scanGenerations nameEq 0 [] original))
          (trans currentAt (cong Just (matchingStamp
            (currentBirthFromGenerationScan name key world error value nameEq original
              (scanFinalOrdinal (scanGenerations nameEq 0 [] original))
              (scanFinalLive (scanGenerations nameEq 0 [] original))
              (generationScan (scanGenerations nameEq 0 [] original)) actor current currentAt))))
  where
    0 matchingStamp : {current : RegistrationGeneration name} ->
      CurrentGenerationBirth name key world error value original actor current ->
      current = MkRegistrationGeneration actor ordinal
    matchingStamp (MkCurrentGenerationBirth parent component birth stamp) =
      case l3r1ClassifiedInsertOccurrence classified of
        (deletedBirth ** exactDeleted) =>
          trans stamp (trans (cong (MkRegistrationGeneration actor)
            (uniqueInsertionPosition unique actor parent (ChildOf (deletedParent classified))
              component (deletedComponent classified) birth deletedBirth)) exactDeleted)

||| Original childlessness for an actually present canonical withdrawal.
||| The restriction concerns only the chosen original generation's membership
||| in this capital's first deletion step. No no-episode premise is passed in.
public export
0 l3r2FirstSelectedWithdrawalChildless :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (original : Transitions initial finalState) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (actor : name) -> (ordinal : Nat) ->
  (0 withdrawn : Elem (MkRegistrationGeneration actor ordinal)
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule capital)))) ->
  (0 first : Elem (MkRegistrationGeneration actor ordinal)
    (l3r1FirstDeletionGenerations (reductionDeletionDerivation (capitalReduction capital)))) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} actor (registry finalState) = Just fiber) ->
  hasChild {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} actor (registry finalState) = False
l3r2FirstSelectedWithdrawalChildless nameEq keyEq protocol original capital unique actor ordinal
  withdrawn first fiber found =
    l3r1FirstSelectionChildless protocol nameEq keyEq (reductionDeletionDerivation (capitalReduction capital))
      actor (MkRegistrationGeneration actor ordinal)
      (l3r2ClassifiedPresentInOriginalScan nameEq keyEq protocol original capital unique actor ordinal
        (canonicalWithdrawnClassified capital (MkRegistrationGeneration actor ordinal) withdrawn) fiber found)
      first
