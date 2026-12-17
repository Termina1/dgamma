module DGamma.L2R111SameInsertedPayload

import DGamma.Calculus

%default total
%unbound_implicits off

||| Read a component equality from two labels of the same physical cell.
||| No equality decision on components or snapshots is used.
export
0 sameInsertedPayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b : SystemState name key value world error} -> (edge : Transition a b) ->
  (child : name) -> (parent : Parent name) -> (old, selected : Component key value world error) ->
  (0 originalLabel : transitionAction edge = OInsert child parent old) ->
  (0 reachedLabel : transitionAction edge = OInsert child parent selected) -> old = selected
sameInsertedPayload {name} {key} {world} {error} {value} edge child parent old selected originalLabel reachedLabel =
  cong readComponent (trans (sym originalLabel) reachedLabel)
  where
    0 readComponent : Action name key value world error -> Component key value world error
    readComponent (OInsert _ _ seen) = seen
    readComponent _ = old
