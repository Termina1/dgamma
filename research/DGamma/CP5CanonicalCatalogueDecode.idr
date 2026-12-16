module DGamma.CP5CanonicalCatalogueDecode

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization

import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedCatalogue
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 readEntryAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (label : Nat -> Action name key value world error) ->
  (ids : List Nat) -> WordCatalogEntries protocol (map label ids) -> (id : Nat) -> Elem id ids -> ActionCatalogEntries protocol (label id)
readEntryAt label (id :: _) (here, _) _ Here = here
readEntryAt label (_ :: rest) (_, later) id (There member) = readEntryAt label rest later id member

private
0 elemUnique : {id : Nat} -> {ids : List Nat} -> UniqueKeys ids -> (first, second : Elem id ids) -> first = second
elemUnique (UniqueCons fresh tail) Here Here = Refl
elemUnique (UniqueCons fresh tail) Here (There later) = void (fresh later)
elemUnique (UniqueCons fresh tail) (There later) Here = void (fresh later)
elemUnique (UniqueCons fresh tail) (There first) (There second) = cong There (elemUnique tail first second)

||| One derived permit function for the finite ID domain. Its only arbitrary
||| branch is the supplied fallback outside that domain; no selected or
||| source occurrence can read that branch.
export
0 permitFromDecodedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (label : Nat -> Action name key value world error) ->
  (ids : List Nat) -> WordCatalogEntries protocol (map label ids) ->
  ((id : Nat) -> ActionCatalogEntries protocol (label id)) ->
  (id : Nat) -> ActionCatalogEntries protocol (label id)
permitFromDecodedWord label ids table fallback id = case isElem id ids of
  Yes present => readEntryAt label ids table id present
  No _ => fallback id

private
0 permitReadsNativeEntry : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (label : Nat -> Action name key value world error) ->
  (ids : List Nat) -> UniqueKeys ids -> (table : WordCatalogEntries protocol (map label ids)) ->
  (fallback : (id : Nat) -> ActionCatalogEntries protocol (label id)) ->
  (id : Nat) -> (member : Elem id ids) -> permitFromDecodedWord {protocol} label ids table fallback id = readEntryAt {protocol} label ids table id member
permitReadsNativeEntry {protocol} label ids unique table fallback id member with (isElem id ids)
  permitReadsNativeEntry {protocol} label ids unique table fallback id member | Yes other = cong (readEntryAt {protocol} label ids table id) (elemUnique unique other member)
  permitReadsNativeEntry {protocol} label ids unique table fallback id member | No none = void (none member)

private
0 completeReadWordCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (label : Nat -> Action name key value world error) ->
  (ids : List Nat) -> (expected : WordCatalogEntries protocol (map label ids)) ->
  (permits : (id : Nat) -> ActionCatalogEntries protocol (label id)) ->
  ((id : Nat) -> (member : Elem id ids) -> permits id = readEntryAt {protocol} label ids expected id member) ->
  readWordCatalog {protocol} label permits ids = expected
completeReadWordCatalogue {protocol} label [] () permits reads = Refl
completeReadWordCatalogue {protocol} label (id :: rest) (entry, later) permits reads =
  cong2 (,) (reads id Here) (completeReadWordCatalogue {protocol} label rest later permits (\other, member => reads other (There member)))

||| The permit function reproduces the exact original finite table in the
||| decoded chronology, even when several distinct IDs have the same action.
export
0 decodedWordCatalogueExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (label : Nat -> Action name key value world error) ->
  (ids : List Nat) -> UniqueKeys ids -> (expected : WordCatalogEntries protocol (map label ids)) ->
  (fallback : (id : Nat) -> ActionCatalogEntries protocol (label id)) ->
  readWordCatalog {protocol} label (permitFromDecodedWord {protocol} label ids expected fallback) ids = expected
decodedWordCatalogueExact {protocol} label ids unique expected fallback = completeReadWordCatalogue {protocol} label ids expected
  (permitFromDecodedWord {protocol} label ids expected fallback) (permitReadsNativeEntry {protocol} label ids unique expected fallback)

private
0 readPermitsCong : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  (permit, actual : (id : Nat) -> ActionCatalogEntries protocol (label id)) ->
  ((id : Nat) -> Elem id ids -> permit id = actual id) ->
  readWordCatalog {protocol} label permit ids = readWordCatalog {protocol} label actual ids
readPermitsCong {protocol} label [] permit actual same = Refl
readPermitsCong {protocol} label (id :: tail) permit actual same = cong2 (,) (same id Here)
  (readPermitsCong {protocol} label tail permit actual (\other, later => same other (There later)))

||| The complete source decoding provides the common alphabet with a
||| finite catalogue of exact native permits. No equality of the two
||| originals' current cursor positions, or external catalogue law, is used.
export
0 catalogueForDecodedNativeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  (ids : List Nat) -> Reorders (numberSlots 0 (length (first :: rest))) ids ->
  (word : CanonicalWord ne ke (map (slotLabel first rest) ids) trace) -> RegistrationDiscipline protocol ne trace ->
  (fallback : WordCatalogEntries protocol (map slotAction (first :: rest))) ->
  (catalogue : WordCatalogEntries protocol (map slotAction (first :: rest)) **
    WordTagsApproved protocol word (readWordCatalog {protocol} (slotLabel first rest) (catalogueAtID protocol first rest catalogue) ids))
catalogueForDecodedNativeWord {name} {key} {world} {error} {value} ne ke protocol first rest ids reorders word discipline fallback =
  case nativeWordCatalogue protocol word discipline of
    (native ** approved) => certify native approved
  where
    0 certify : (native : WordCatalogEntries protocol (map (slotLabel first rest) ids)) -> WordTagsApproved protocol word native ->
      (catalogue : WordCatalogEntries protocol (map slotAction (first :: rest)) **
        WordTagsApproved protocol word (readWordCatalog {protocol} (slotLabel first rest) (catalogueAtID protocol first rest catalogue) ids))
    certify native approved = (table ** replace {p = WordTagsApproved protocol word} (sym exact) approved)
      where
        0 permits : (id : Nat) -> ActionCatalogEntries protocol (slotLabel first rest id)
        permits = permitFromDecodedWord {protocol} (slotLabel first rest) ids native (catalogueAtID protocol first rest fallback)
        0 table : WordCatalogEntries protocol (map slotAction (first :: rest))
        table = catalogueFromPermits protocol first rest permits
        0 exact : readWordCatalog {protocol} (slotLabel first rest) (catalogueAtID protocol first rest table) ids = native
        exact = trans (readPermitsCong {protocol} (slotLabel first rest) ids (catalogueAtID protocol first rest table) permits
          (\id, member => readCatalogueFromPermits protocol first rest permits id (snd (reordersSameVertices reorders id) member)))
          (decodedWordCatalogueExact {protocol} (slotLabel first rest) ids
            (reordersUnique reorders (numberSlotsDistinct 0 (length (first :: rest)))) native (catalogueAtID protocol first rest fallback))
