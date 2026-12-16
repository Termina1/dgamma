module DGamma.CP5CanonicalReducedCatalogue

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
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
