module DGamma.L2R99CheckedValueCongruence

import Data.Maybe

%default total
%unbound_implicits off

||| Carry a successful checked equation by congruence in the whole input
||| and result label. The evaluator is abstract: no action case is unfolded.
export
0 checkedValueCongruence : {0 action, tag, state : Type} ->
  (0 evaluate : action -> Maybe (tag, state)) ->
  {0 oldAction, newAction : action} -> {0 oldTag, newTag : tag} -> {0 target : state} ->
  (0 actionEq : oldAction = newAction) -> (0 tagEq : oldTag = newTag) ->
  (0 checked : evaluate oldAction = Just (oldTag, target)) ->
  evaluate newAction = Just (newTag, target)
checkedValueCongruence evaluate actionEq tagEq checked =
  trans (sym (cong evaluate actionEq)) (trans checked (cong (\label => Just (label, target)) tagEq))
