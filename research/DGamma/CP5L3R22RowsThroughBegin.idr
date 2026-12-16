module DGamma.CP5L3R22RowsThroughBegin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ActivationPutOrigins
import DGamma.CP5L3R22CarryOpening
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22OpeningRows
import DGamma.CP5L3R22ParentBoundary
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22ParentSpan
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| A Begin with a live stamp installs its real head as the new marker. A
||| retained old row must be foreign. The Nothing branch also excludes a same
||| owner old row, because every authenticated old activation has a live stamp.
public export
0 l3r22RowsThroughBegin :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, current, middle, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {site : Nat} -> {index : RegistrationIndexState name} ->
  (actor : name) -> (edge : Transition current middle) -> (rest : Transitions middle finalState) ->
  transitionAction edge = LBegin actor ->
  L3R22IndexPrefix nameEq whole (MoreTransitions edge rest) site index ->
  L3R22OpeningRows nameEq whole (MoreTransitions edge rest) index ->
  L3R22OpeningRows nameEq whole rest (advanceRegistrationIndex @{nameEq} site (the (Action name key value world error) (LBegin actor)) index)
l3r22RowsThroughBegin {name} {key} {world} {error} {value} {nameEq} {middle} {finalState} {whole} {site}
  {index = index@(MkRegistrationIndexState live activations counts deleted)} actor edge rest shape scanned earlier =
    observed (lookupCurrentGeneration @{nameEq} actor live) Refl
  where
    0 distinctBoundary : (query : name) -> Not (query = actor) ->
      Not (L3R22ParentBoundary query (the (Action name key value world error) (LBegin actor)))
    distinctBoundary _ apart L3R22BoundaryBegin = apart Refl

    0 notMissing : (query : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{nameEq} actor live = Nothing ->
      lookupCurrentGeneration @{nameEq} query live = Just stamp -> Not (query = actor)
    notMissing _ stamp absent found Refl = nothingIsNotJust (trans (sym absent) found)

    0 keep : {next : RegistrationIndexState name} -> indexedLiveGenerations next = live ->
      (query : name) -> (activation : RegistrationActivation name) -> Not (query = actor) ->
      Elem (query, activation) activations -> L3R22ParentOpening nameEq query activation whole rest next
    keep unchanged query activation apart member =
      l3r22CarryOpening site edge rest (LBegin actor) shape unchanged (distinctBoundary query apart)
        (authenticateOpeningRow earlier query activation member)

    0 observed : (seen : Maybe (RegistrationGeneration name)) -> lookupCurrentGeneration @{nameEq} actor live = seen ->
      L3R22OpeningRows nameEq whole rest (advanceRegistrationIndex @{nameEq} site
        (the (Action name key value world error) (LBegin actor)) index)
    observed Nothing exact = rewrite exact in MkL3R22OpeningRows (uniqueOpeningKeys earlier)
      (\query, activation, member => keep Refl query activation
        (notMissing query (activationParentGeneration activation) exact
          (stampAtCut (authenticateOpeningRow earlier query activation member))) member)
    observed (Just stamp) exact = rewrite exact in
      case l3r22ActivationPutOrigins nameEq actor (MkRegistrationActivation stamp site) activations (uniqueOpeningKeys earlier) of
        (unique, origins) => MkL3R22OpeningRows unique (readRow stamp exact origins)
      where
        0 readRow : (stamp : RegistrationGeneration name) ->
          lookupCurrentGeneration @{nameEq} actor live = Just stamp ->
          ((query : name) -> (activation : RegistrationActivation name) ->
            Elem (query, activation) (putParentActivation @{nameEq} actor (MkRegistrationActivation stamp site) activations) ->
            Either ((query, activation) = (actor, MkRegistrationActivation stamp site))
              (Elem (query, activation) activations, Not (query = actor))) ->
          (query : name) -> (activation : RegistrationActivation name) ->
          Elem (query, activation) (putParentActivation @{nameEq} actor (MkRegistrationActivation stamp site) activations) ->
          L3R22ParentOpening nameEq query activation whole rest
            (MkRegistrationIndexState live (putParentActivation @{nameEq} actor (MkRegistrationActivation stamp site) activations) counts deleted)
        readRow stamp checked origins query activation member = case origins query activation member of
          Left new => replace
            {p = \entry => L3R22ParentOpening nameEq (fst entry) (snd entry) whole rest
               (MkRegistrationIndexState live (putParentActivation @{nameEq} actor (MkRegistrationActivation stamp site) activations) counts deleted)}
            (sym new) (MkL3R22ParentOpening {nameEq} {parent = actor} {activation = MkRegistrationActivation stamp site}
              _ _ (MkRegistrationIndexState live activations counts deleted) edge rest scanned shape checked (L3R22SpanEmpty rest) checked)
          Right (old, apart) => keep Refl query activation apart old
