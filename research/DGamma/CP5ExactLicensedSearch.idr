module DGamma.CP5ExactLicensedSearch

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5NativeCandidateIDs
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Pure search inputs supplied by a physical, cursor-safe seed trace.
||| No effect comparison, trace independence, or selected witness is a field.
public export
record ReachedLicensedSeed {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
  {initial, final : SystemState name key value world error} (seed : Transitions initial final)
  (edge : Nat -> Nat -> Bool) (rank : Nat -> Nat) (label : Nat -> Action name key value world error)
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) (roster : List Nat) where
  constructor MkReachedLicensedSeed
  0 seedRosterDistinct : UniqueKeys roster
  0 seedEmptyOrigin : bindings (registry initial) = []
  seedIDs : List Nat
  0 seedPermutation : Reorders roster seedIDs
  0 seedChronology : Chronology edge seedIDs
  0 seedPhysicalWord : CanonicalWord ne ke (map label seedIDs) seed
  0 seedProvisionTotal : TraceComponentsTotal ne ke seed
  0 seedQuiet : quiet @{ne} @{ke} final = True
  0 seedHealthy : noFailedFibers final = True
  0 seedCursorSafe : cursorWordSafe seedPhysicalWord = True
  0 seedApproved : WordTagsApproved protocol seedPhysicalWord (readWordCatalog {protocol} label permits seedIDs)

public export
0 reachedSelectionExecution : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial : SystemState name key value world error} -> {edge : Nat -> Nat -> Bool} ->
  {label : Nat -> Action name key value world error} -> {ids : List Nat} ->
  LicensedGuardWord name key world error value protocol ne ke initial edge label ids ->
  CertifiedActionTrace name key world error value ne ke initial
reachedSelectionExecution selected = wordExecution (checkedWordRun (nativeGuardWord selected))

||| Least native search with authentic indexed seed coverage. The witness
||| and the ID correspondence both refer to the very same selected tape.
export
0 normalizeReachedLicensedSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {seed : Transitions initial final} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} -> {roster : List Nat} ->
  (source : ReachedLicensedSeed ne ke protocol seed edge rank label permits roster) ->
  (least : LeastCheckedWord rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
    (checkLicensedGuardCandidate ne ke protocol initial (seedEmptyOrigin source) edge label permits) (allOccurrenceOrders roster) **
    ids : NativeCandidateIDs ne ke seed (certifiedTrace (reachedSelectionExecution (selectedWitness least))) **
    (cursorWordSafe (physicalWordL ids) = True, cursorWordSafe (physicalWordR ids) = True))
normalizeReachedLicensedSeed {ne} {ke} {protocol} {edge} {rank} {label} {permits} {roster} source =
  connect (normalizeLicensedFromSource ne ke protocol (seedEmptyOrigin source) edge rank label permits roster
    (seedIDs source) (seedPermutation source) (seedChronology source) (seedPhysicalWord source)
    (seedProvisionTotal source) (seedQuiet source) (seedHealthy source) (seedCursorSafe source) (seedApproved source))
  where
    0 connect : (best : LeastCheckedWord rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
        (checkLicensedGuardCandidate ne ke protocol initial (seedEmptyOrigin source) edge label permits) (allOccurrenceOrders roster)) ->
      (least : LeastCheckedWord rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
        (checkLicensedGuardCandidate ne ke protocol initial (seedEmptyOrigin source) edge label permits) (allOccurrenceOrders roster) **
        ids : NativeCandidateIDs ne ke seed (certifiedTrace (reachedSelectionExecution (selectedWitness least))) **
    (cursorWordSafe (physicalWordL ids) = True, cursorWordSafe (physicalWordR ids) = True))
    connect best = (best ** MkNativeCandidateIDs label (seedIDs source) (selectedWord best)
      (reordersUnique (seedPermutation source) (seedRosterDistinct source)) (reordersUnique (occurrenceEnumerationSound roster (enumerated best)) (seedRosterDistinct source))
      (seedPhysicalWord source) (wordEvidence (checkedWordRun (nativeGuardWord (selectedWitness best))))
      (\id, member => fst (reordersSameVertices (occurrenceEnumerationSound roster (enumerated best)) id)
        (snd (reordersSameVertices (seedPermutation source) id) member))
      (\id, member => fst (reordersSameVertices (seedPermutation source) id)
        (snd (reordersSameVertices (occurrenceEnumerationSound roster (enumerated best)) id) member)) **
      (seedCursorSafe source, nativeWordCursorSafety (selectedWitness best)))

0 sameCheckedEvidence : {a : Type} -> {x, y : a} -> (0 first, second : x = y) -> first = second
sameCheckedEvidence Refl Refl = Refl

||| Rechecking a fixed canonical action word has one actual dependent
||| tape, not just one endpoint. Fired's check witness is erased.
export
0 reachedWordTraceIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalL, finalR : SystemState name key value world error} -> {left : Transitions initial finalL} ->
  {right : Transitions initial finalR} -> {ne : DecEq name} -> {ke : DecEq key} -> {word : List (Action name key value world error)} ->
  CanonicalWord ne ke word left -> CanonicalWord ne ke word right ->
  the (end : SystemState name key value world error ** Transitions initial end) (finalL ** left) = (finalR ** right)
reachedWordTraceIdentity WordEnd right = case right of WordEnd => Refl
reachedWordTraceIdentity {ne} {ke} (WordStep action tagL checkedL restL tailL) right = case right of
  WordStep _ tagR checkedR restR tailR => case justInjective (trans (sym checkedL) checkedR) of
    Refl => case sameCheckedEvidence checkedL checkedR of
      Refl => cong (\(end ** suffix) => (end ** MoreTransitions (Fired ne ke action tagR checkedR) suffix))
        (reachedWordTraceIdentity tailL tailR)
