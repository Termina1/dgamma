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

export
0 originalPacketsInOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, lo : SystemState name key value world error} -> {source : Transitions first lo} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq source) ->
  RemovalOrderReplay (sortingAdjacentDerivation (capitalSorted capital)) ->
  (a, b : LocatedGeneratedOrchestration name key world error value nameEq (canonicalTrace (canonicalSchedule capital))) ->
  (prev : OriginalReleaseTransport name key world error value nameEq (canonicalOccurrenceCorrespondence capital) a) ->
  (next : OriginalReleaseTransport name key world error value nameEq (canonicalOccurrenceCorrespondence capital) b) ->
  LT (locatedActionOrdinal (generatedOccurrence a)) (locatedActionOrdinal (generatedOccurrence b)) ->
  LT (locatedActionOrdinal (generatedOccurrence (originalReleasePacket prev)))
     (locatedActionOrdinal (generatedOccurrence (originalReleasePacket next)))
originalPacketsInOrder nameEq keyEq protocol capital admissible a b prev next ordered =
  replace {p = \n => LT n (locatedActionOrdinal (generatedOccurrence (originalReleasePacket next)))} (sym (originalReleaseAt prev))
    (replace {p = LT (locatedActionOrdinal (replayActionOrigin (canonicalOccurrenceCorrespondence capital) (replayRemoveHit prev)))}
      (sym (originalReleaseAt next))
      (canonicalRemoveOriginsStrict nameEq keyEq protocol capital admissible (replayRemoveHit prev) (replayRemoveHit next)
        (replace {p = \n => LT n (locatedActionOrdinal (replayRemoveHit next))} (sym (replayRemoveAt prev))
          (replace {p = LT (locatedActionOrdinal (generatedOccurrence a))} (sym (replayRemoveAt next)) ordered))))
