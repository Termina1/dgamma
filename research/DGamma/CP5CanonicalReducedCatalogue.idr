module DGamma.CP5CanonicalReducedCatalogue

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalCatalogueTagSet
import DGamma.CP5CanonicalNativeTag
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 physicalActionWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> Transitions first end -> List (Action name key value world error)
physicalActionWord NoTransitions = []
physicalActionWord (MoreTransitions step rest) = transitionAction step :: physicalActionWord rest

||| Use the dictionary alignment of each actual edge, instead of assuming
||| a reconstructed execution happens to be the native source tape.
export
0 physicalCanonicalWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> AlignedTransitions name key world error value ne ke trace ->
  CanonicalWord ne ke (physicalActionWord trace) trace
physicalCanonicalWord AlignedEnd = WordEnd
physicalCanonicalWord (AlignedStep action tag checked rest next) =
  WordStep action tag checked rest (physicalCanonicalWord next)

private
0 nativeStepCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  {first, cut, end : SystemState name key value world error} -> {rest : Transitions cut end} ->
  (action : Action name key value world error) -> RegistrationStepDiscipline protocol ne action first rest ->
  (catalogue : ActionCatalogEntries protocol action **
    actual : RegistrationStepProvenance protocol ne action first ** ActualTagApproved protocol ne action {cut = first} catalogue actual)
nativeStepCatalogue protocol ne (OInsert _ Root _) rank = (() ** rank ** ())
nativeStepCatalogue protocol ne (OInsert _ (ChildOf _) _) (yielded, _) =
  ([MkCatalogEntry (yieldTag yielded) (catalogYieldsComponent yielded)] ** yielded ** Here)
nativeStepCatalogue protocol ne (ORetire _) _ = (() ** () ** ())
nativeStepCatalogue protocol ne (ORemove _) _ = (() ** () ** ())
nativeStepCatalogue protocol ne (LBegin _) _ = (() ** () ** ())
nativeStepCatalogue protocol ne (LAdvance _) _ = (() ** () ** ())
nativeStepCatalogue protocol ne (LDivert _) _ = (() ** () ** ())
nativeStepCatalogue protocol ne (LLeave _) _ = (() ** () ** ())
nativeStepCatalogue protocol ne (LUnload _) _ = (() ** () ** ())

||| The actual source catalogue is obtainable even for a retimed native
||| reduced tape. Each authorized tag is accompanied by its real catalog
||| equation for the exact component in the labelled occurrence.
export
0 nativeWordCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> {ne : DecEq name} -> {ke : DecEq key} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {actions : List (Action name key value world error)} -> (word : CanonicalWord ne ke actions trace) ->
  RegistrationDiscipline protocol ne trace ->
  (catalogue : WordCatalogEntries protocol actions ** WordTagsApproved protocol word catalogue)
nativeWordCatalogue protocol WordEnd RegistrationDisciplineEnd = (() ** ())
nativeWordCatalogue {ne} protocol (WordStep action tag checked rest next) (RegistrationDisciplineStep _ _ license later) =
  case nativeStepCatalogue protocol ne {rest} action license of
    (entry ** actual ** permitted) => case nativeWordCatalogue protocol next later of
      (catalogue ** remaining) => ((entry, catalogue) ** (actual ** (permitted, remaining)))

private
0 nativeStepSubset : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (ne : DecEq name) ->
  {first, cut, end : SystemState name key value world error} -> {rest : Transitions cut end} ->
  (action : Action name key value world error) -> (disc : RegistrationStepDiscipline protocol ne action first rest) ->
  (allowed : ActionCatalogEntries protocol action) ->
  (actual : RegistrationStepProvenance protocol ne action first) -> ActualTagApproved protocol ne action {cut = first} allowed actual ->
  ActionTagsSubset protocol action (fst (nativeStepCatalogue protocol ne {first} {rest} action disc)) allowed
nativeStepSubset protocol ne (OInsert _ Root _) _ _ _ _ = ()
nativeStepSubset protocol ne (OInsert _ (ChildOf _) _) (yielded, _) allowed actual approved = keep
  where
    0 keep : (tag : Nat) -> Elem tag [yieldTag yielded] -> Elem tag (map catalogTag allowed)
    keep _ Here = replace {p = \n => Elem n (map catalogTag allowed)} (sym (nativeYieldTagUnique yielded actual)) approved
    keep _ (There empty) = void (uninhabited empty)
nativeStepSubset protocol ne (ORetire _) _ _ _ _ = ()
nativeStepSubset protocol ne (ORemove _) _ _ _ _ = ()
nativeStepSubset protocol ne (LBegin _) _ _ _ _ = ()
nativeStepSubset protocol ne (LAdvance _) _ _ _ _ = ()
nativeStepSubset protocol ne (LDivert _) _ _ _ _ = ()
nativeStepSubset protocol ne (LLeave _) _ _ _ _ = ()
nativeStepSubset protocol ne (LUnload _) _ _ _ _ = ()

||| The decoded witness contributes only the actual tag of each birth.
||| If the same cuts are already covered by the fixed catalogue, the extra
||| singleton table can only repeat entries, never enlarge it.
export
0 nativeWordCatalogueSubset : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> {ne : DecEq name} -> {ke : DecEq key} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {actions : List (Action name key value world error)} -> (word : CanonicalWord ne ke actions trace) ->
  (disc : RegistrationDiscipline protocol ne trace) -> (allowed : WordCatalogEntries protocol actions) -> WordTagsApproved protocol word allowed ->
  WordTagsSubset protocol actions (fst (nativeWordCatalogue protocol word disc)) allowed
nativeWordCatalogueSubset protocol WordEnd RegistrationDisciplineEnd allowed _ = ()
nativeWordCatalogueSubset {ne} {first} protocol (WordStep action tag checked rest next) (RegistrationDisciplineStep _ _ current later) (entries, entriesLater)
    (actual ** (approved, restApproved)) with (nativeStepCatalogue protocol ne {first} {rest} action current) proof headRead
  nativeWordCatalogueSubset {ne} {first} protocol (WordStep action tag checked rest next) (RegistrationDisciplineStep _ _ current later) (entries, entriesLater)
      (actual ** (approved, restApproved)) | (native ** yielded ** at) with (nativeWordCatalogue protocol next later) proof tailRead
    nativeWordCatalogueSubset {ne} {first} protocol (WordStep action tag checked rest next) (RegistrationDisciplineStep _ _ current later) (entries, entriesLater)
        (actual ** (approved, restApproved)) | (native ** yielded ** at) | (remaining ** certified) =
      (replace {p = \head => ActionTagsSubset protocol action head entries} (cong DPair.fst headRead) (nativeStepSubset protocol ne {first} {rest} action current entries actual approved), replace {p = \tail => WordTagsSubset protocol _ tail entriesLater} (cong DPair.fst tailRead) (nativeWordCatalogueSubset protocol next later entriesLater restApproved))
