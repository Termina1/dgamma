module DGamma.CP5L3R52CancelPhysicalPrefix

import DGamma.Calculus

%default total
%unbound_implicits off

||| Cancel a literal shared prefix, with its fixed dependent cut index.
public export
0 l3r52CancelPhysicalPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} ->
  (prior : Transitions first cut) -> (left, right : Transitions cut last) ->
  appendTransitions prior left = appendTransitions prior right -> left = right
l3r52CancelPhysicalPrefix NoTransitions left right same = same
l3r52CancelPhysicalPrefix {name} {key} {world} {error} {value}
    (MoreTransitions edge rest) left right same =
  l3r52CancelPhysicalPrefix rest left right
    (cancelHead edge (appendTransitions rest left) (appendTransitions rest right) same)
  where
    0 cancelHead : {a, b, c : SystemState name key value world error} ->
      (head : Transition a b) -> (xs, ys : Transitions b c) ->
      MoreTransitions head xs = MoreTransitions head ys -> xs = ys
    cancelHead head xs ys sameHead = case sameHead of Refl => Refl
