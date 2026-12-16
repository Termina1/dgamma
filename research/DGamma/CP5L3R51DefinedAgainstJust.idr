module DGamma.CP5L3R51DefinedAgainstJust

import DGamma.Coeffects

%default total
%unbound_implicits off

||| Relational framing at a physically successful cut exposes the generated
||| image, not an equality between that image and the physical projection.
public export
0 l3r51DefinedAgainstJust :
  {a : Type} -> {related : a -> a -> Type} ->
  {seen : Maybe a} -> {physical : a} ->
  PartialRelated a related seen (Just physical) ->
  (image : a ** (seen = Just image, related image physical))
l3r51DefinedAgainstJust (PartialDefined {left} comparison) =
  (left ** (Refl, comparison))
