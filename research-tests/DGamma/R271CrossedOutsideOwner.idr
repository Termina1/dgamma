module DGamma.R271CrossedOutsideOwner

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268NativeCut
import DGamma.R269LocalHit

%default total
%unbound_implicits off

||| This exact crossed occurrence cannot be in the post-pending owner
||| residue. This does not exclude other Removes of the same key there.
public export
0 r271CrossedOutsideOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {target : Transitions initial final} ->
  {at, width : Nat} -> (afterRoot : R268NativeCut target (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) ->
  {request : Action name key value world error} -> {hit : LocatedActionOccurrence request target} ->
  LT (locatedActionOrdinal hit) at -> Not (R269LocalHit (cutFront afterRoot) (cutFront ownerRead) hit)
r271CrossedOutsideOwner {at} afterRoot ownerRead {hit} crossed local = LTImpliesNotGTE crossed
  (lteSuccLeft (replace {p = \n => LTE n (locatedActionOrdinal hit)} (cutWidth afterRoot)
    (replace {p = LTE (transitionCount (cutFront afterRoot))} (sym (localPosition local))
      (lteAddRight (transitionCount (cutFront afterRoot))))))
