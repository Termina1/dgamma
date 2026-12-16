module DGamma.L2R75NativeRequestsAppend

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| Literal append of actual tapes commutes with the full rule-signature
||| projection, without reducing any checked rule application.
export
0 nativeRequestsAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} ->
  (front : Transitions first cut) -> (tail : Transitions cut last) ->
  nativeRequests (appendTransitions front tail) = nativeRequests front ++ nativeRequests tail
nativeRequestsAppend NoTransitions tail = Refl
nativeRequestsAppend (MoreTransitions (Fired ne ke action tag checked) rest) tail =
  cong ((action, tag) ::) (nativeRequestsAppend rest tail)
