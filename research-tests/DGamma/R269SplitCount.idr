module DGamma.R269SplitCount

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianLengthSpike
import DGamma.R268NativeCut

%default total
%unbound_implicits off

public export
0 r269SplitCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at : Nat} -> (cut : R268NativeCut tape at) -> transitionCount tape = at + transitionCount (cutBack cut)
r269SplitCount cut = trans (sym (cong transitionCount (cutExact cut)))
  (trans (o19TransitionCountAppend (cutFront cut) (cutBack cut))
    (cong (\prefixWidth => prefixWidth + transitionCount (cutBack cut)) (cutWidth cut)))
