module DGamma.R252RouteRefusal

import DGamma.R252OrderRoute

%default total
%unbound_implicits off

||| Position of the first refused request, relative to the submitted route.
||| Refusal concerns this interpreter, not nonexistence of a permutation.
public export
data R252RouteRefusal : {name : Type} -> {before, after : List name} ->
  R252OrderRoute name before after -> Type where
  R252RefusedHere : {name : Type} -> {before, middle, after : List name} ->
    {rest : R252OrderRoute name middle after} -> R252RouteRefusal (R252OrderNext {before} middle rest)
  R252RefusedLater : {name : Type} -> {before, middle, after : List name} ->
    {rest : R252OrderRoute name middle after} -> R252RouteRefusal rest ->
    R252RouteRefusal (R252OrderNext {before} middle rest)
