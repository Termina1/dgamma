module DGamma.CP5L3R42MatchedHeadRootEdit

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R42ApplyRootEdit
import DGamma.CP5L3R42ExternalRootEdit
import DGamma.CP5L3R42NativeRootEdit
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked native head at the exact action supplied by its match.
||| No equality between the two native tags or successors is assumed.
public export
0 l3r42MatchedHeadRootEdit :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {before, afterState, end : SystemState name key value world error} ->
  (edge : Transition before afterState) -> {rest : Transitions afterState end} ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  (action : Action name key value world error) -> transitionAction edge = action ->
  (selected : name) -> (own : Dec (selected = actionOwner action)) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)) =
  l3r42ApplyRootEdit id (l3r42ExternalRootEdit action own)
    (l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)))
l3r42MatchedHeadRootEdit {nameEq} {keyEq} {before} {afterState} edge aligned action exact selected own =
  case aligned of
    AlignedStep native tag checked _ _ => l3r42NativeRootEdit nameEq keyEq selected action own before afterState tag
      (replace {p = \op => applyAction @{nameEq} @{keyEq} op before = Just (tag, afterState)} exact
        (checkedActionProjects nameEq keyEq native before afterState tag checked))
