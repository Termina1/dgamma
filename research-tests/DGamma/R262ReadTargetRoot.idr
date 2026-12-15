module DGamma.R262ReadTargetRoot

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R262TargetCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked equation of the selected pending root as the physical
||| head of the aligned post-core segment. No later edge is inspected.
public export
0 r262ReadTargetRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {word : List (Action name key value world error, RuleTag)} -> {position : Nat} ->
  {root : name} -> {component : Component key value world error} ->
  (cut : R262TargetCut tape position word root component) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (targetRootEdge cut) (targetAfterRoot cut)) ->
  checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) (rightCut cut) = Just (OInsertTag, rootEnd cut)
r262ReadTargetRoot {name} {key} {world} {error} {value} nameEq keyEq cut aligned =
  readHead (targetRootEdge cut) (targetAfterRoot cut) aligned (targetRootAction cut) (targetRootRule cut)
  where
    0 readHead : {before, after, end : SystemState name key value world error} ->
      (edge : Transition before after) -> (tail : Transitions after end) ->
      AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge tail) ->
      transitionAction edge = OInsert root Root component -> transitionTag edge = OInsertTag ->
      checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) before = Just (OInsertTag, after)
    readHead _ _ (AlignedStep _ _ checked _ _) action rule =
      case action of
        Refl => case rule of
          Refl => checked
