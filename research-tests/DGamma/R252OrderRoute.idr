module DGamma.R252OrderRoute

%default total
%unbound_implicits off

||| A finite request, not a pure permutation witness. Each requested word
||| must separately pass the selector on the tape reached just before it.
public export
data R252OrderRoute : (name : Type) -> List name -> List name -> Type where
  R252OrderDone : {name : Type} -> {order : List name} -> R252OrderRoute name order order
  R252OrderNext : {name : Type} -> {before, after : List name} ->
    (middle : List name) -> R252OrderRoute name middle after -> R252OrderRoute name before after
