module DGamma.L2R108CheckedOnCell

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R108NativeDecisions

%default total
%unbound_implicits off

||| Align the observed label and rule, preserving the original decisions.
export
0 checkedOnCell : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b : SystemState name key value world error} -> (edge : Transition a b) ->
  (op : Action name key value world error) -> (tag : RuleTag) ->
  (0 label : transitionAction edge = op) -> (0 rule : transitionTag edge = tag) ->
  checkedApplyAction @{fst (nativeDecisions edge)} @{snd (nativeDecisions edge)} op a = Just (tag, b)
checkedOnCell {a} {b} (Fired ne ke actual observed checked) op tag label rule =
  replace {p = \req => checkedApplyAction @{ne} @{ke} (fst req) a = Just (snd req, b)} (cong2 (,) label rule) checked
