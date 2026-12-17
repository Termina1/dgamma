module DGamma.CP5L3R22RowsThroughInsert

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22CarryOpening
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22LiveInsertIsForeign
import DGamma.CP5L3R22OpeningRows
import DGamma.CP5L3R22ParentBoundary
import DGamma.CP5L3R22ParentOpening
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| All existing activation keys cross a native insertion as foreign rows.
||| The live and activation projections let this same argument consume either
||| classification of generated insertion, without identifying their counts.
public export
0 l3r22RowsThroughInsert :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, middle, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {site : Nat} ->
  {index, nextIndex : RegistrationIndexState name} ->
  (actor : name) -> (role : Parent name) -> (component : Component key value world error) ->
  (edge : Transition current middle) -> (rest : Transitions middle finalState) ->
  transitionAction edge = OInsert actor role component ->
  L3R22IndexPrefix nameEq whole (MoreTransitions edge rest) site index ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  indexedParentActivations nextIndex = indexedParentActivations index ->
  indexedLiveGenerations nextIndex = advanceGenerationEnvironment @{nameEq} site
    (OInsert actor role component) (indexedLiveGenerations index) ->
  L3R22OpeningRows nameEq whole (MoreTransitions edge rest) index ->
  L3R22OpeningRows nameEq whole rest nextIndex
l3r22RowsThroughInsert {name} {key} {world} {error} {value} {nameEq} {middle} {finalState} {whole} {site} {index} {nextIndex}
  actor role component edge rest shape scanned aligned keys live earlier =
    MkL3R22OpeningRows (replace {p = \xs => UniqueKeys (map fst xs)} (sym keys) (uniqueOpeningKeys earlier)) readRow
  where
    0 distinctBoundary : (query : name) -> Not (query = actor) ->
      Not (L3R22ParentBoundary query (the (Action name key value world error) (OInsert actor role component)))
    distinctBoundary _ apart L3R22BoundaryInsert = apart Refl

    0 carryRow : (query : name) -> (activation : RegistrationActivation name) ->
      L3R22ParentOpening nameEq query activation whole (MoreTransitions edge rest) index ->
      L3R22ParentOpening nameEq query activation whole rest nextIndex
    carryRow query activation opening = l3r22CarryOpening site edge rest (OInsert actor role component) shape live
      (distinctBoundary query (l3r22LiveInsertIsForeign edge rest scanned aligned actor role component shape
        query (activationParentGeneration activation) (stampAtCut opening))) opening

    0 readRow : (query : name) -> (activation : RegistrationActivation name) ->
      Elem (query, activation) (indexedParentActivations nextIndex) ->
      L3R22ParentOpening nameEq query activation whole rest nextIndex
    readRow query activation member = carryRow query activation
      (authenticateOpeningRow earlier query activation (replace {p = Elem (query, activation)} keys member))
