module DGamma.R251GapBoundary

import DGamma.Calculus
import DGamma.CP3
import DGamma.R251SerialGap
import DGamma.R251SerialAppendCount
import Data.Nat

%default total
%unbound_implicits off

||| The later offset is at least the earlier offset because it extends
||| the exact earlier prefix by the producer-owned native gap.
public export
0 r251GapBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, second : SystemState name key value world error} ->
  (prior : Transitions initial first) -> (later : Transitions initial second) ->
  R251SerialGap name key world error value prior later ->
  LTE (transitionCount prior) (transitionCount later)
r251GapBoundary prior later (R251Gap gap exact) =
  replace {p = LTE (transitionCount prior)}
    (trans (sym (r251SerialAppendCount prior gap)) (cong transitionCount exact))
    (lteAddRight (transitionCount prior))
