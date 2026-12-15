module DGamma.R268JoinTail

import DGamma.Calculus
import DGamma.CP3
import DGamma.R268JoinCuts
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| Joining the prefixes changes neither the end state nor the suffix
||| left by the second physical cut.
public export
0 r268JoinTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at, width : Nat} -> (outer : R268NativeCut tape at) -> (inner : R268NativeCut (cutBack outer) width) ->
  the (state : SystemState name key value world error ** Transitions state final)
    (cutState (r268JoinCuts outer inner) ** cutBack (r268JoinCuts outer inner)) = (cutState inner ** cutBack inner)
r268JoinTail (MkR268NativeCut _ _ _ _ _) (MkR268NativeCut _ _ _ _ _) = Refl
