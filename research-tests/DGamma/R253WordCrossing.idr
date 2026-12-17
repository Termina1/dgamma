module DGamma.R253WordCrossing

%default total
%unbound_implicits off

||| One adjacent crossing of actual labels. The predicates are deliberately
||| abstract: the native crossing certificate must justify them separately.
public export
data R253WordCrossing : {item : Type} ->
  (leftOK, rightOK : item -> Bool) -> List item -> List item -> Type where
  R253CrossHere : {item : Type} -> {leftOK, rightOK : item -> Bool} ->
    (left, right : item) -> (tail : List item) ->
    (0 approvedLeft : leftOK left = True) -> (0 approvedRight : rightOK right = True) ->
    R253WordCrossing leftOK rightOK (left :: right :: tail) (right :: left :: tail)
  R253CrossThere : {item : Type} -> {leftOK, rightOK : item -> Bool} -> {before, after : List item} ->
    (head : item) -> R253WordCrossing leftOK rightOK before after ->
    R253WordCrossing leftOK rightOK (head :: before) (head :: after)
