module DGamma.CP5L3R22RowsThroughOrdinary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R11PlainLiveAdvance
import DGamma.CP5L3R22ActivationDeleteOrigins
import DGamma.CP5L3R22CarryOpening
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22OpeningRows
import DGamma.CP5L3R22ParentBoundary
import DGamma.CP5L3R22RowsThroughBegin
import DGamma.CP5L3R22RowsThroughInsert
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Process a native index action. Unload and Remove eliminate exactly
||| their owner's marker. Other owners' markers travel over the same edge.
public export
0 l3r22RowsThroughOrdinary :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, middle, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {site : Nat} -> {index : RegistrationIndexState name} ->
  (action : Action name key value world error) ->
  (edge : Transition current middle) -> (rest : Transitions middle finalState) ->
  transitionAction edge = action ->
  L3R22IndexPrefix nameEq whole (MoreTransitions edge rest) site index ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  L3R22OpeningRows nameEq whole (MoreTransitions edge rest) index ->
  L3R22OpeningRows nameEq whole rest (advanceRegistrationIndex @{nameEq} site action index)
l3r22RowsThroughOrdinary {name} {key} {world} {error} {value} {nameEq} {middle} {finalState} {whole} {site}
  {index = (MkRegistrationIndexState live activations counts deleted)} action edge rest shape scanned aligned earlier =
    step action shape
  where
    0 passive : (act : Action name key value world error) -> transitionAction edge = act ->
      indexedParentActivations (advanceRegistrationIndex @{nameEq} site act (MkRegistrationIndexState live activations counts deleted)) = activations ->
      ((query : name) -> Not (L3R22ParentBoundary query act)) ->
      L3R22OpeningRows nameEq whole rest (advanceRegistrationIndex @{nameEq} site act (MkRegistrationIndexState live activations counts deleted))
    passive act exact keys clear = MkL3R22OpeningRows
      (replace {p = \xs => UniqueKeys (map fst xs)} (sym keys) (uniqueOpeningKeys earlier))
      (\query, activation, member =>
        l3r22CarryOpening site edge rest act exact (l3r11PlainLiveAdvance nameEq site act (MkRegistrationIndexState live activations counts deleted)) (clear query)
          (authenticateOpeningRow earlier query activation (replace {p = Elem (query, activation)} keys member)))

    0 closing : (actor : name) -> (act : Action name key value world error) -> transitionAction edge = act ->
      indexedParentActivations (advanceRegistrationIndex @{nameEq} site act (MkRegistrationIndexState live activations counts deleted)) = deleteParentActivation @{nameEq} actor activations ->
      ((query : name) -> Not (query = actor) -> Not (L3R22ParentBoundary query act)) ->
      L3R22OpeningRows nameEq whole rest (advanceRegistrationIndex @{nameEq} site act (MkRegistrationIndexState live activations counts deleted))
    closing actor act exact keys clear = case l3r22ActivationDeleteOrigins nameEq actor activations (uniqueOpeningKeys earlier) of
      (unique, origins) => MkL3R22OpeningRows (replace {p = \xs => UniqueKeys (map fst xs)} (sym keys) unique)
        (\query, activation, member => case origins query activation (replace {p = Elem (query, activation)} keys member) of
          (old, apart) => l3r22CarryOpening site edge rest act exact (l3r11PlainLiveAdvance nameEq site act (MkRegistrationIndexState live activations counts deleted)) (clear query apart)
            (authenticateOpeningRow earlier query activation old))

    0 step : (act : Action name key value world error) -> transitionAction edge = act ->
      L3R22OpeningRows nameEq whole rest (advanceRegistrationIndex @{nameEq} site act (MkRegistrationIndexState live activations counts deleted))
    step (OInsert actor Root component) exact =
      l3r22RowsThroughInsert actor Root component edge rest exact scanned aligned Refl Refl earlier
    step (OInsert actor (ChildOf parent) component) exact =
      l3r22RowsThroughInsert actor (ChildOf parent) component edge rest exact scanned aligned Refl Refl earlier
    step (LBegin actor) exact = l3r22RowsThroughBegin actor edge rest exact scanned earlier
    step act@(ORemove actor) exact = closing actor act exact Refl clear
      where
        0 clear : (query : name) -> Not (query = actor) -> Not (L3R22ParentBoundary query (the (Action name key value world error) (ORemove actor)))
        clear _ apart L3R22BoundaryRemove = apart Refl
    step act@(LUnload actor) exact = closing actor act exact Refl clear
      where
        0 clear : (query : name) -> Not (query = actor) -> Not (L3R22ParentBoundary query (the (Action name key value world error) (LUnload actor)))
        clear _ apart L3R22BoundaryUnload = apart Refl
    step act@(ORetire actor) exact = passive act exact Refl clear
      where
        0 clear : (query : name) -> Not (L3R22ParentBoundary query (the (Action name key value world error) (ORetire actor)))
        clear query hit impossible
    step act@(LAdvance actor) exact = passive act exact Refl clear
      where
        0 clear : (query : name) -> Not (L3R22ParentBoundary query (the (Action name key value world error) (LAdvance actor)))
        clear query hit impossible
    step act@(LDivert actor) exact = passive act exact Refl clear
      where
        0 clear : (query : name) -> Not (L3R22ParentBoundary query (the (Action name key value world error) (LDivert actor)))
        clear query hit impossible
    step act@(LLeave actor) exact = passive act exact Refl clear
      where
        0 clear : (query : name) -> Not (L3R22ParentBoundary query (the (Action name key value world error) (LLeave actor)))
        clear query hit impossible
