module DGamma.L2R109RequestedHead

import Data.List
import DGamma.Calculus
import DGamma.L2R109RequestedTape

%default total
%unbound_implicits off

||| Consume one request with fresh dependent indices, and keep the exact
||| physical split separately from the edge's action and tag equalities.
export
0 onRequestedHead : {name, key, world, error : Type} -> {value : key -> Type} -> {result : Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {0 op : Action name key value world error} -> {0 tag : RuleTag} ->
  {0 word : List (Action name key value world error, RuleTag)} ->
  RequestedTape tape ((op, tag) :: word) ->
  (0 next : {0 b : SystemState name key value world error} -> (edge : Transition a b) -> (tail : Transitions b z) ->
    (0 label : transitionAction edge = op) -> (0 rule : transitionTag edge = tag) -> RequestedTape tail word ->
    (0 split : MoreTransitions edge tail = tape) -> result) -> result
onRequestedHead (RequestsStep edge {tail} label rule remaining) next = next edge tail label rule remaining Refl
