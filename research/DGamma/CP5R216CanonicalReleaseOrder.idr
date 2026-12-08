module DGamma.CP5R216CanonicalReleaseOrder

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5R216OriginalRelease
import DGamma.CP5R216NativeReplayOrder
import DGamma.CP5R216DeletionOrder
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Deletion is monotone on retained locations; sorting is monotone here
||| specifically by its actual source-local removal choices.
export
0 canonicalRemoveOriginsStrict :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, lo : SystemState name key value world error} -> {source : Transitions first lo} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq source) ->
  RemovalOrderReplay (sortingAdjacentDerivation (capitalSorted capital)) ->
  {a, b : name} -> (early : LocatedActionOccurrence (ORemove a) (canonicalTrace (canonicalSchedule capital))) ->
  (late : LocatedActionOccurrence (ORemove b) (canonicalTrace (canonicalSchedule capital))) ->
  LT (locatedActionOrdinal early) (locatedActionOrdinal late) ->
  LT (locatedActionOrdinal (replayActionOrigin (canonicalOccurrenceCorrespondence capital) early))
     (locatedActionOrdinal (replayActionOrigin (canonicalOccurrenceCorrespondence capital) late))
canonicalRemoveOriginsStrict nameEq keyEq protocol
  (MkIndependentCanonicalSchedule premises reduction ordering sorted supportTransport accounting _ Refl classified) admissible early late ordered =
    deletionChainOriginsStrict nameEq keyEq protocol (reductionDeletionDerivation reduction)
      (replayActionOrigin (sortingOccurrenceCorrespondence sorted) early)
      (replayActionOrigin (sortingOccurrenceCorrespondence sorted) late)
      (removalOrderAcrossReplay (sortingAdjacentDerivation sorted) admissible early late ordered)
