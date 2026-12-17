module DGamma.R249OpenRequest

import DGamma.Calculus

%default total
%unbound_implicits off

||| Only opening-life requests, with no unloading or orchestration request.
||| Advance does not assert a Finish tag; that evidence belongs to the edge.
public export
data R249OpenRequest :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Type where
  R249OpenBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
    (actor : name) -> R249OpenRequest (the (Action name key value world error) (LBegin actor))
  R249OpenAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
    (actor : name) -> R249OpenRequest (the (Action name key value world error) (LAdvance actor))
