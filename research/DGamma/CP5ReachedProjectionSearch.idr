module DGamma.CP5ReachedProjectionSearch

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalCatalogueDecode
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedCatalogue
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProjectionDeck
import DGamma.CP5ReachedProjectionEndpoint
import DGamma.CP5ReachedProjectionTape
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Adapt the actual closing-free source tape to the shared finite native
||| search. Its slots are numbered in original retained chronology; all
||| annotations are derived from real ranked birth licences. A paired
||| caller may contribute additional typed permits for these same slots.
export
0 reachedProjectionLicensedSeed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} -> {withdrawn : List name} ->
  (physical : ReachedTapeData ne ke protocol original) ->
  ((a : name) -> supportedActiveAt @{ne} a final = True -> Not (Elem a withdrawn)) ->
  (seed : ReachedProjectionTape ne ke protocol withdrawn Z original initial) ->
  (events : List (RegistrationEvent name key world error value)) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  projectedSlots seed = first :: rest ->
  WordCatalogEntries protocol (map slotAction (first :: rest)) ->
  (table : WordCatalogEntries protocol (map slotAction (first :: rest)) **
    ReachedLicensedSeed ne ke protocol (projectedTape seed) (reachedSlotEdge ne (first :: rest))
      (stableSlotPriority (stableSlotKeys ne protocol final (rootBirthAnchors 0 original) events (transitionCount original) (first :: rest)))
      (slotLabel first rest) (catalogueAtID protocol first rest table) (numberSlots 0 (length (first :: rest))))
reachedProjectionLicensedSeed {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {final} {original} physical outside seed events first rest slotsExact extra =
  attach (projectedWord seed) (projectedWordSafe seed) (projectedLicenses seed) (reachedProjectionHealth physical outside seed)
  where
    0 ids : List Nat
    ids = numberSlots 0 (length (first :: rest))

    0 result : Type
    result = (table : WordCatalogEntries protocol (map slotAction (first :: rest)) **
      ReachedLicensedSeed ne ke protocol (projectedTape seed) (reachedSlotEdge ne (first :: rest))
        (stableSlotPriority (stableSlotKeys ne protocol final (rootBirthAnchors 0 original) events (transitionCount original) (first :: rest)))
        (slotLabel first rest) (catalogueAtID protocol first rest table) ids)

    0 labels : map (slotLabel first rest) ids = map slotAction (projectedSlots seed)
    labels = trans (reachedDeckLabels first rest) (sym (cong (map slotAction) slotsExact))

    0 pack : (word : CanonicalWord ne ke (map (slotLabel first rest) ids) (projectedTape seed)) ->
      cursorWordSafe word = True -> WordLicenses protocol word ->
      (quiet @{ne} @{ke} (projectedEnd seed) = True, noFailedFibers (projectedEnd seed) = True) -> result
    pack word safe licenses (quietEnd, healthy) =
      case catalogueForDecodedNativeWord ne ke protocol first rest ids (reflexiveRoster ids) word
        (wordDiscipline protocol word licenses (reachedWordNeverRecovers word safe)) extra of
          (table ** approved) => (table ** MkReachedLicensedSeed (numberSlotsDistinct 0 (length (first :: rest))) (reachedEmpty0 physical)
            ids (reflexiveRoster ids) (reachedDeckChronology ne (first :: rest) 0 (length (first :: rest))) word
            (projectedTotal seed) quietEnd healthy safe approved)

    0 attach : (word : CanonicalWord ne ke (map slotAction (projectedSlots seed)) (projectedTape seed)) ->
      cursorWordSafe word = True -> WordLicenses protocol word ->
      (quiet @{ne} @{ke} (projectedEnd seed) = True, noFailedFibers (projectedEnd seed) = True) -> result
    attach word safe licenses health = convert (map slotAction (projectedSlots seed)) labels word safe licenses
      where
        0 convert : (seen : List (Action name key value world error)) -> map (slotLabel first rest) ids = seen ->
          (word : CanonicalWord ne ke seen (projectedTape seed)) -> cursorWordSafe word = True -> WordLicenses protocol word -> result
        convert _ Refl word safe licenses = pack word safe licenses health
