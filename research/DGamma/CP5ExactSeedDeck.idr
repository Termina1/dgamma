module DGamma.CP5ExactSeedDeck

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
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactProjectSeed
import DGamma.CP5ExactScannedSeed
import DGamma.CP5ExactSeedPositions
import DGamma.CP5ExactSeedPrefix
import DGamma.CP5ReachedProjectionDeck
import DGamma.CP5ReachedPruning
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the literal labels of the scanner-indexed retained slots in the
||| checked physical word; this is a change of its action-list index only.
export
0 exactSeedSlotWord : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {model : ExactPhysicalRealization ne ke whole stage effect} -> {index : RegistrationIndexState name} ->
  (scan : ExactScannedSeed {protocol} model index) ->
  (word : CanonicalWord ne ke (map slotAction (seedSlots (exactProjectedSeed (generatedSeed scan))))
    (seedTracePrefix (exactProjectedSeed (generatedSeed scan))) ** (cursorWordSafe word = True, WordLicenses protocol word))
exactSeedSlotWord {name} {key} {world} {error} {value} {ne} {ke} {protocol} scan =
  transport (seedSlotLabels (exactProjectedSeed (generatedSeed scan))) (seedPrefixWord (exactProjectedSeed (generatedSeed scan)))
    (seedPrefixSafe (exactProjectedSeed (generatedSeed scan))) (seedPrefixLicenses (exactProjectedSeed (generatedSeed scan)))
  where
    0 transport : {acts : List (Action name key value world error)} ->
      map slotAction (seedSlots (exactProjectedSeed (generatedSeed scan))) = acts ->
      (word : CanonicalWord ne ke acts (seedTracePrefix (exactProjectedSeed (generatedSeed scan)))) ->
      cursorWordSafe word = True -> WordLicenses protocol word ->
      (word : CanonicalWord ne ke (map slotAction (seedSlots (exactProjectedSeed (generatedSeed scan))))
        (seedTracePrefix (exactProjectedSeed (generatedSeed scan))) ** (cursorWordSafe word = True, WordLicenses protocol word))
    transport Refl word safe license = (word ** (safe, license))

||| The physical seed's birth freshness is authenticated by its retained
||| source positions, not by comparing only its set of action labels.
export
0 exactScannedSeedFresh : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {model : ExactPhysicalRealization ne ke whole stage effect} -> {index : RegistrationIndexState name} ->
  (scan : ExactScannedSeed {protocol} model index) -> UniqueRawNameInsertions name key world error value ne ke whole ->
  UniqueRawNameInsertions name key world error value ne ke (seedTracePrefix (exactProjectedSeed (generatedSeed scan)))
exactScannedSeedFresh scan original = exactSeedFreshFromRetained (exactSeedRetainedWord (exactProjectedSeed (generatedSeed scan)))
  (fst (exactSeedSlotWord scan)) original

||| Authenticate the actual native seed as an inhabitant of the shared
||| stable-rank licensed deck. Optional extra permits may carry tags from
||| the other source but are not used to make the seed itself executable.
export
0 exactScannedLicensedSeed :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {model : ExactPhysicalRealization ne ke original stage effect} -> {index : RegistrationIndexState name} ->
  (seed : ExactScannedSeed {protocol} model index) -> bindings (registry initial) = [] ->
  (events : List (RegistrationEvent name key world error value)) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  seedSlots (exactProjectedSeed (generatedSeed seed)) = first :: rest ->
  WordCatalogEntries protocol (map slotAction (first :: rest)) ->
  (table : WordCatalogEntries protocol (map slotAction (first :: rest)) **
    ReachedLicensedSeed ne ke protocol (seedTracePrefix (exactProjectedSeed (generatedSeed seed))) (reachedSlotEdge ne (first :: rest))
      (stableSlotPriority (stableSlotKeys ne protocol final (rootBirthAnchors 0 original) events (transitionCount original) (first :: rest)))
      (slotLabel first rest) (catalogueAtID protocol first rest table) (numberSlots 0 (length (first :: rest))))
exactScannedLicensedSeed {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {final} {original} seed empty events first rest slotsExact extra =
  attach (exactSeedSlotWord seed)
  where
    0 ids : List Nat
    ids = numberSlots 0 (length (first :: rest))

    0 result : Type
    result = (table : WordCatalogEntries protocol (map slotAction (first :: rest)) **
      ReachedLicensedSeed ne ke protocol (seedTracePrefix (exactProjectedSeed (generatedSeed seed))) (reachedSlotEdge ne (first :: rest))
        (stableSlotPriority (stableSlotKeys ne protocol final (rootBirthAnchors 0 original) events (transitionCount original) (first :: rest)))
        (slotLabel first rest) (catalogueAtID protocol first rest table) ids)

    0 labels : map (slotLabel first rest) ids = map slotAction (seedSlots (exactProjectedSeed (generatedSeed seed)))
    labels = trans (reachedDeckLabels first rest) (sym (cong (map slotAction) slotsExact))

    0 pack : (word : CanonicalWord ne ke (map (slotLabel first rest) ids) (seedTracePrefix (exactProjectedSeed (generatedSeed seed)))) ->
      cursorWordSafe word = True -> WordLicenses protocol word -> result
    pack word safe licenses =
      case catalogueForDecodedNativeWord ne ke protocol first rest ids (reflexiveRoster ids) word
        (wordDiscipline protocol word licenses (reachedWordNeverRecovers word safe)) extra of
          (table ** approved) => (table ** MkReachedLicensedSeed (numberSlotsDistinct 0 (length (first :: rest))) empty
            ids (reflexiveRoster ids) (reachedDeckChronology ne (first :: rest) 0 (length (first :: rest))) word
            (seedPrefixTotal (exactProjectedSeed (generatedSeed seed))) (generatedSeedQuiet seed) (generatedSeedHealthy seed) safe approved)

    0 convert : {acts : List (Action name key value world error)} -> map (slotLabel first rest) ids = acts ->
      (word : CanonicalWord ne ke acts (seedTracePrefix (exactProjectedSeed (generatedSeed seed)))) ->
      cursorWordSafe word = True -> WordLicenses protocol word -> result
    convert Refl word safe licenses = pack word safe licenses

    0 attach : (word : CanonicalWord ne ke (map slotAction (seedSlots (exactProjectedSeed (generatedSeed seed))))
        (seedTracePrefix (exactProjectedSeed (generatedSeed seed))) ** (cursorWordSafe word = True, WordLicenses protocol word)) -> result
    attach (word ** (safe, licenses)) = convert labels word safe licenses
