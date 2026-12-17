module DGamma.R269RetapeOrdinal

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Reassociation or a readback equality does not change the cut of an
||| occurrence transported along that equality.
public export
0 r269RetapeOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {old, new : Transitions initial final} ->
  {request : Action name key value world error} -> (0 exact : old = new) ->
  (hit : LocatedActionOccurrence request old) ->
  locatedActionOrdinal (replace {p = LocatedActionOccurrence request} exact hit) = locatedActionOrdinal hit
r269RetapeOrdinal Refl hit = Refl
