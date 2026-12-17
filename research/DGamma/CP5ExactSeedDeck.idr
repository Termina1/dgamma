module DGamma.CP5ExactSeedDeck

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalCatalogueDecode
import DGamma.CP5CanonicalCatalogRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5ConfluenceDeletionChainSpike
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
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5ReachedProjectionDeck
import DGamma.CP5ReachedProjectionInventory
import DGamma.CP5ReachedPruneInputs
import DGamma.CP5ReachedPruning
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Effects
import DGamma.Metatheory
import Data.List.Elem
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

||| Use the accepted common birth scan in the left reference namespace.
export
0 exactLeftPruneScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, endL, endR : SystemState name key value world error} ->
  {left : Transitions first endL} -> {right : Transitions first endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) ->
  ReachedPruneScan ne left (leftFinalIndex (generatedRegistrationTree inputs)) (leftChronology (retainedBirthChronologies roster))
exactLeftPruneScan {ne} {inputs} roster = MkReachedPruneScan (leftChronologyScan (retainedBirthChronologies roster))
  (deletedClassificationForcesLeftScannerDiscardSpike ne (generatedGenerationBijection inputs)
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))
    (generationTraceCorrespondence (generatedRegistrationTree inputs)))

0 locateBirthEvent : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> {y : b} -> Elem y (map f xs) ->
  (x : a ** (Elem x xs, f x = y))
locateBirthEvent f (_ :: _) Here = (_ ** (Here, Refl))
locateBirthEvent f (_ :: rest) (There later) = case locateBirthEvent f rest later of
  (x ** (inside, exact)) => (x ** (There inside, exact))

0 tabulateBirthDeck : {name, key, world, error : Type} -> {value : key -> Type} -> {protocol : RegistrationProtocol key value world error} ->
  (slots : List (GuardSlot name key world error value)) ->
  ((child, parent : name) -> (code : Component key value world error) -> Elem (OInsert child (ChildOf parent) code) (projectedChildBirths slots) ->
    List (CatalogEntry protocol code)) -> WordCatalogEntries protocol (map slotAction slots)
tabulateBirthDeck [] entry = ()
tabulateBirthDeck (MkGuardSlot _ _ (OInsert child (ChildOf parent) code) :: rest) entry =
  (entry child parent code Here, tabulateBirthDeck rest (\n, p, c, later => entry n p c (There later)))
tabulateBirthDeck (MkGuardSlot _ _ (OInsert _ Root _) :: rest) entry = ((), tabulateBirthDeck rest entry)
tabulateBirthDeck (MkGuardSlot _ _ (ORetire _) :: rest) entry = ((), tabulateBirthDeck rest entry)
tabulateBirthDeck (MkGuardSlot _ _ (ORemove _) :: rest) entry = ((), tabulateBirthDeck rest entry)
tabulateBirthDeck (MkGuardSlot _ _ (LBegin _) :: rest) entry = ((), tabulateBirthDeck rest entry)
tabulateBirthDeck (MkGuardSlot _ _ (LAdvance _) :: rest) entry = ((), tabulateBirthDeck rest entry)
tabulateBirthDeck (MkGuardSlot _ _ (LDivert _) :: rest) entry = ((), tabulateBirthDeck rest entry)
tabulateBirthDeck (MkGuardSlot _ _ (LLeave _) :: rest) entry = ((), tabulateBirthDeck rest entry)
tabulateBirthDeck (MkGuardSlot _ _ (LUnload _) :: rest) entry = ((), tabulateBirthDeck rest entry)

||| Every kept generated birth reads its two checked source-cut permits
||| from the common retained birth roster. Cursor tags need not agree.
export
0 exactLeftBirthCatalogue : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} -> {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {model : ExactPhysicalRealization ne ke left stage effect} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) ->
  ReachedPruneData ne ke protocol left -> RegistrationDiscipline protocol ne right ->
  (seed : ExactScannedSeed {protocol} model (leftFinalIndex (generatedRegistrationTree inputs))) ->
  WordCatalogEntries protocol (map slotAction (seedSlots (exactProjectedSeed (generatedSeed seed))))
exactLeftBirthCatalogue {name} {key} {world} {error} {value} {protocol} {inputs} roster physical disciplined seed =
  tabulateBirthDeck (seedSlots (exactProjectedSeed (generatedSeed seed))) entry
  where
    0 childCode : {n, m, p, q : name} -> {a, b : Component key value world error} ->
      the (Action name key value world error) (OInsert n (ChildOf p) a) = OInsert m (ChildOf q) b -> a = b
    childCode Refl = Refl

    0 entry : (child, parent : name) -> (code : Component key value world error) ->
      Elem (OInsert child (ChildOf parent) code) (projectedChildBirths (seedSlots (exactProjectedSeed (generatedSeed seed)))) ->
      List (CatalogEntry protocol code)
    entry child parent code appears = case locateBirthEvent eventBirthAction (leftChronology (retainedBirthChronologies roster))
      (replace {p = Elem (OInsert child (ChildOf parent) code)}
        (reachedRetainedChildWord (exactLeftPruneScan roster) (pruneFresh physical) (exactSeedRetainedWord (exactProjectedSeed (generatedSeed seed)))) appears) of
      (event ** (inWord, label)) => case o20ChronologyLeftCovered (chronologyPairing (retainedBirthChronologies roster)) event inWord of
        (peer ** (overThere, matched)) =>
          [ replace {p = CatalogEntry protocol} (childCode label)
              (catalogEntryAtRetainedBirth (pruneDiscipline physical) (l3r22LocateRetainedCut (leftChronologyScan (retainedBirthChronologies roster)) event inWord)),
            replace {p = CatalogEntry protocol} (trans (sym (matchedComponent matched)) (childCode label))
              (catalogEntryAtRetainedBirth disciplined (l3r22LocateRetainedCut (rightChronologyScan (retainedBirthChronologies roster)) peer overThere)) ]

||| Complete nonempty left-reference seed authentication. Both original
||| birth permits and the real projected guard witnesses populate its deck.
export
0 exactLeftScannedLicensedSeed : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} -> {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {model : ExactPhysicalRealization ne ke left stage effect} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) ->
  ReachedPruneData ne ke protocol left -> RegistrationDiscipline protocol ne right ->
  (seed : ExactScannedSeed {protocol} model (leftFinalIndex (generatedRegistrationTree inputs))) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  seedSlots (exactProjectedSeed (generatedSeed seed)) = first :: rest ->
  (table : WordCatalogEntries protocol (map slotAction (first :: rest)) **
    ReachedLicensedSeed ne ke protocol (seedTracePrefix (exactProjectedSeed (generatedSeed seed))) (reachedSlotEdge ne (first :: rest))
      (stableSlotPriority (stableSlotKeys ne protocol finalL (rootBirthAnchors 0 left) (leftChronology (retainedBirthChronologies roster))
        (transitionCount left) (first :: rest))) (slotLabel first rest) (catalogueAtID protocol first rest table) (numberSlots 0 (length (first :: rest))))
exactLeftScannedLicensedSeed {protocol} roster original rightDiscipline seed first rest readSlots =
  exactScannedLicensedSeed seed (pruneEmpty0 original) (leftChronology (retainedBirthChronologies roster)) first rest readSlots
    (replace {p = \slots => WordCatalogEntries protocol (map slotAction slots)} readSlots
      (exactLeftBirthCatalogue roster original rightDiscipline seed))

||| If the retained deck has no slots, its actual seed is the empty tape.
||| No arbitrary fallback name or action is needed to represent this case.
export
0 exactScannedEmptyWord : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {stage : name -> Type} -> {effect : (actor : name) -> stage actor -> EffFn gamma} ->
  {model : ExactPhysicalRealization ne ke original stage effect} -> {index : RegistrationIndexState name} ->
  (seed : ExactScannedSeed {protocol} model index) -> seedSlots (exactProjectedSeed (generatedSeed seed)) = [] ->
  CanonicalWord ne ke [] (seedTracePrefix (exactProjectedSeed (generatedSeed seed)))
exactScannedEmptyWord {ne} {ke} seed noSlots = replace {p = \actions => CanonicalWord ne ke actions (seedTracePrefix (exactProjectedSeed (generatedSeed seed)))}
  (cong (map slotAction) noSlots) (fst (exactSeedSlotWord seed))
