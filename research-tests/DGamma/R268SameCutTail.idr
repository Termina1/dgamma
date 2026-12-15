module DGamma.R268SameCutTail

import DGamma.Calculus
import DGamma.CP3
import DGamma.R264EqualWidthSuffix
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| Joining the owner read to the mapped image requires equality of their
||| physical cuts. This equality identifies both state AND native suffix.
public export
0 r268SameCutTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at, other : Nat} -> (left : R268NativeCut tape at) -> (right : R268NativeCut tape other) -> at = other ->
  the (state : SystemState name key value world error ** Transitions state final) (cutState left ** cutBack left) =
    (cutState right ** cutBack right)
r268SameCutTail left right same =
  r264EqualWidthSuffix (cutFront left) (cutBack left) (cutFront right) (cutBack right)
    (trans (cutExact left) (sym (cutExact right)))
    (trans (cutWidth left) (trans same (sym (cutWidth right))))
