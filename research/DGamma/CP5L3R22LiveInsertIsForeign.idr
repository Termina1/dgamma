module DGamma.CP5L3R22LiveInsertIsForeign

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionRetainedAction
import DGamma.CP5L3R22CurrentFiberAtCut
import DGamma.CP5L3R22IndexPrefix
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At an aligned native insert, an already-current stamped name cannot be
||| the inserted name. This uses actual registry presence and the checked
||| edge's absence guard, not global name uniqueness or an assumed boundary.
public export
0 l3r22LiveInsertIsForeign :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, middle, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {site : Nat} -> {index : RegistrationIndexState name} ->
  (edge : Transition current middle) -> (rest : Transitions middle finalState) ->
  L3R22IndexPrefix nameEq whole (MoreTransitions edge rest) site index ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (actor : name) -> (role : Parent name) -> (component : Component key value world error) ->
  transitionAction edge = OInsert actor role component ->
  (query : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} query (indexedLiveGenerations index) = Just stamp ->
  Not (query = actor)
l3r22LiveInsertIsForeign {name} {key} {world} {error} {value} {nameEq} {keyEq} {current} {middle}
  edge rest scanned aligned _ role component shape query stamp found Refl =
    case l3r22CurrentFiberAtCut scanned aligned query stamp found of
      ((fiber ** present), AlignedStep action tag checked _ _) =>
        nothingIsNotJust (trans (sym (successfulInsertAbsent nameEq keyEq query role component current middle tag
          (replace {p = \act => applyAction @{nameEq} @{keyEq} act current = Just (tag, middle)} shape
            (checkedActionProjects nameEq keyEq action current middle tag checked)))) present)
