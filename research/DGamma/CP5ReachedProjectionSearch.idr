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
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5CanonicalRetainedInputs
import DGamma.Core
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedPrintedPremises
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProjectionDeck
import DGamma.CP5ReachedProjectionEndpoint
import DGamma.CP5ReachedProjectionPair
import DGamma.CP5ReachedProjectionSource
import DGamma.CP5ReachedPruning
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

public export
record ReachedMinimumOnDeck {name, key, world, error : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key} {protocol : RegistrationProtocol key value world error}
  {initial, final : SystemState name key value world error} {tape : Transitions initial final}
  {edge : Nat -> Nat -> Bool}
  (priority : Nat -> Nat) (label : Nat -> Action name key value world error)
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) (roster : List Nat)
  (seed : ReachedLicensedSeed ne ke protocol tape edge priority label permits roster) where
  constructor MkReachedMinimumOnDeck
  0 reachedLeast : LeastCheckedWord priority (LicensedGuardWord name key world error value protocol ne ke initial edge label)
    (checkLicensedGuardCandidate ne ke protocol initial (seedEmptyOrigin seed) edge label permits) (allOccurrenceOrders roster)
  0 reachedIDs : NativeCandidateIDs ne ke tape (certifiedTrace (reachedSelectionExecution (selectedWitness reachedLeast)))
  0 reachedSafeSeed : cursorWordSafe (physicalWordL reachedIDs) = True
  0 reachedSafeMinimum : cursorWordSafe (physicalWordR reachedIDs) = True

||| Empty completion needs no fictitious fallback actor. Nonempty
||| completion returns the actual guard-checked minimum of the full deck,
||| with a physical ID correspondence to the very same source seed.
public export
data ReachedProjectionMinimum :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} -> {withdrawn : List name} ->
  (seed : ReachedProjectionTape ne ke protocol withdrawn Z original initial) -> List (RegistrationEvent name key world error value) -> Type where
  ReachedEmptyMinimum :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial, final : SystemState name key value world error} -> {original : Transitions initial final} -> {withdrawn : List name} ->
    {seed : ReachedProjectionTape ne ke protocol withdrawn Z original initial} -> {events : List (RegistrationEvent name key world error value)} ->
    (0 exact : projectedSlots seed = []) -> ReachedProjectionMinimum seed events
  ReachedNonemptyMinimum :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {initial, final : SystemState name key value world error} -> {original : Transitions initial final} -> {withdrawn : List name} ->
    {seed : ReachedProjectionTape ne ke protocol withdrawn Z original initial} -> {events : List (RegistrationEvent name key world error value)} ->
    (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
    (0 exact : projectedSlots seed = first :: rest) ->
    (table : WordCatalogEntries protocol (map slotAction (first :: rest))) ->
    (0 witnessed : ReachedLicensedSeed ne ke protocol (projectedTape seed) (reachedSlotEdge ne (first :: rest))
      (stableSlotPriority (stableSlotKeys ne protocol final (rootBirthAnchors 0 original) events (transitionCount original) (first :: rest)))
      (slotLabel first rest) (catalogueAtID protocol first rest table) (numberSlots 0 (length (first :: rest)))) ->
    (0 minimum : ReachedMinimumOnDeck
      (stableSlotPriority (stableSlotKeys ne protocol final (rootBirthAnchors 0 original) events (transitionCount original) (first :: rest)))
      (slotLabel first rest) (catalogueAtID protocol first rest table) (numberSlots 0 (length (first :: rest))) witnessed) ->
    ReachedProjectionMinimum seed events

public export
0 reachedMinimumExecution :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} -> {withdrawn : List name} ->
  {seed : ReachedProjectionTape ne ke protocol withdrawn Z original initial} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedProjectionMinimum seed events -> CertifiedActionTrace name key world error value ne ke initial
reachedMinimumExecution {seed} (ReachedEmptyMinimum _) = MkCertifiedActionTrace (projectedEnd seed) (projectedTape seed) (projectedTotal seed)
reachedMinimumExecution (ReachedNonemptyMinimum _ _ _ _ _ minimum) = reachedSelectionExecution (selectedWitness (reachedLeast minimum))

||| The complete selection pass, seeded by the real projected reference.
export
0 normalizeProjectedReference :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  ReachedEpisodeInputs protocol inputs -> (projection : ReachedPairProjection protocol inputs) ->
  ReachedProjectionMinimum (projectedReference projection) (rightChronology (retainedBirthChronologies (projectedGuardInputs projection)))
normalizeProjectedReference {name} {key} {world} {error} {value} {protocol} physical projection =
  inspect (projectedSlots (projectedReference projection)) Refl
  where
    0 result : Type
    result = ReachedProjectionMinimum (projectedReference projection)
      (rightChronology (retainedBirthChronologies (projectedGuardInputs projection)))

    0 inspect : (slots : List (GuardSlot name key world error value)) -> projectedSlots (projectedReference projection) = slots -> result
    inspect [] exact = ReachedEmptyMinimum exact
    inspect (first :: rest) exact = case reachedProjectionLicensedSeed (physicalRight physical)
      (reachedActiveOutsideWithdrawals (physicalRight physical) (projectedReferenceScan projection))
      (projectedReference projection) (rightChronology (retainedBirthChronologies (projectedGuardInputs projection)))
      first rest exact (replace {p = \rows => WordCatalogEntries protocol (map slotAction rows)} exact (reachedPairBirthCatalogue physical projection)) of
        (table ** witnessed) => case normalizeReachedLicensedSeed witnessed of
          (least ** ids ** (safeSeed, safeWinner)) => ReachedNonemptyMinimum first rest exact table witnessed
            (MkReachedMinimumOnDeck least ids safeSeed safeWinner)

||| Guard-legal selection half of the repaired native Theorem 73(1), under
||| the printed observational independence premise and ambient silence.
||| The exact-native premise proves more than needed for construction:
||| neither printed Def.60 value is converted into replay independence.
export
0 theorem73CanonicalSeedOrderFreePrinted :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (values : (k : key) -> Equivalence (value k)) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> ReachedEpisodeInputs protocol inputs ->
  PrintedTapeIndependent ne ke values left -> PrintedTapeIndependent ne ke values right ->
  (projection : ReachedPairProjection protocol inputs **
    ReachedProjectionMinimum (projectedReference projection) (rightChronology (retainedBirthChronologies (projectedGuardInputs projection))))
theorem73CanonicalSeedOrderFreePrinted values inputs physical _ _ =
  certify (reachedPairProjection inputs physical)
  where
    0 certify : (projection : ReachedPairProjection protocol inputs) ->
      (packed : ReachedPairProjection protocol inputs ** ReachedProjectionMinimum (projectedReference packed)
        (rightChronology (retainedBirthChronologies (projectedGuardInputs packed))))
    certify projection = (projection ** normalizeProjectedReference physical projection)
