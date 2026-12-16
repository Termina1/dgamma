module DGamma.CP5L3R64AlignedEdge

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked head at a physical split, using exactly the whole
||| original's dictionaries. Only the single edge is identified.
public export
0 l3r64AlignedEdge :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> (edge : Transition before afterState) ->
  (remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions edge remaining) = whole) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (action : Action name key value world error ** tag : RuleTag **
   checked : (checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) **
   edge = Fired {before} {afterState} nameEq keyEq action tag checked)
l3r64AlignedEdge {name} {key} {world} {error} {value} nameEq keyEq {before} {afterState} physical edge remaining split aligned =
  readHead edge (snd (alignedAppendSplit physical (MoreTransitions edge remaining)
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned)))
  where
    0 readHead : (observed : Transition before afterState) ->
      AlignedTransitions name key world error value nameEq keyEq (MoreTransitions observed remaining) ->
      (action : Action name key value world error ** tag : RuleTag **
       checked : (checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) **
       observed = Fired {before} {afterState} nameEq keyEq action tag checked)
    readHead _ (AlignedStep action tag checked _ _) = (action ** tag ** checked ** Refl)
