module DGamma.CP5L3R4HistoryOriginalCurrent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryPlan
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R4HistoryOriginalBirth
import DGamma.CP5L3R4LocateSelection
import DGamma.CP5L3R4LocatedSelection
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| For a physically present original row, reconcile the genuine arbitrary
||| history birth with the native current scan of that same original tape.
||| No arbitrary reduced-to-original transport of currentness is assumed.
export
0 l3r4HistoryOriginalCurrent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, finalState, survivor : SystemState name key value world error} ->
  (trace : Transitions initial finalState) -> {target : Transitions initial survivor} ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq trace) ->
  (derivation : ClosingFreeDeletionDerivation name key world error value protocol nameEq keyEq trace target) ->
  (stamp : RegistrationGeneration name) -> (0 inHistory : Elem stamp (closingFreeDeletionGenerations derivation)) ->
  (fiber : Fiber name key value world error) ->
  (0 found : lookupFiber {name} {key} {value} {world} {error} @{nameEq} (generationName stamp) (registry finalState) = Just fiber) ->
  Elem (generationName stamp, stamp) (scanFinalLive (scanGenerations nameEq 0 [] trace))
l3r4HistoryOriginalCurrent {name} {key} {world} {error} {value} nameEq keyEq trace premises unique
  derivation stamp inHistory fiber found =
    case l3r4HistoryOriginalBirth derivation stamp (l3r4LocateSelection derivation stamp inHistory) of
      (parent ** component ** birth ** exact) =>
        case currentDomainFromEmptyScan name key world error value nameEq keyEq trace
          (scanFinalOrdinal (scanGenerations nameEq 0 [] trace)) (scanFinalLive (scanGenerations nameEq 0 [] trace))
          (generationScan (scanGenerations nameEq 0 [] trace))
          (replayAligned (chainReplayCapital premises)) (replayInitialEmpty (chainReplayCapital premises))
          (generationName stamp) fiber found of
          (current ** currentAt) =>
            currentGenerationEntryFromLookup nameEq (generationName stamp) stamp
              (scanFinalLive (scanGenerations nameEq 0 [] trace))
              (trans currentAt (cong Just (matchBirth birth exact
               (currentBirthFromGenerationScan name key world error value nameEq trace
                (scanFinalOrdinal (scanGenerations nameEq 0 [] trace)) (scanFinalLive (scanGenerations nameEq 0 [] trace))
                (generationScan (scanGenerations nameEq 0 [] trace)) (generationName stamp) current currentAt))))
  where
    0 matchBirth : {current : RegistrationGeneration name} -> {parent : name} ->
      {component : Component key value world error} ->
      (historyBirth : LocatedGeneratedRegistration (generationName stamp) parent component trace) ->
      (0 historyExact : registrationGeneration historyBirth = stamp) ->
      CurrentGenerationBirth name key world error value trace (generationName stamp) current -> current = stamp
    matchBirth {parent} {component} historyBirth historyExact
      (MkCurrentGenerationBirth currentParent currentComponent actual currentExact) =
        trans currentExact
          (trans (cong (MkRegistrationGeneration (generationName stamp))
            (uniqueInsertionPosition unique (generationName stamp) currentParent (ChildOf parent)
              currentComponent component actual (generatedRegistrationActionOccurrence historyBirth))) historyExact)
