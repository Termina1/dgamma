module DGamma.R254ReadAfterPrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Drop the actual prefix while retaining the additive physical coordinate.
public export
0 r254ReadAfterPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  (prior : Transitions first middle) -> (tail : Transitions middle last) -> (position : Nat) ->
  rawClosingActionAt name key world error value (transitionCount prior + position) (appendTransitions prior tail) =
  rawClosingActionAt name key world error value position tail
r254ReadAfterPrefix NoTransitions tail position = Refl
r254ReadAfterPrefix (MoreTransitions step rest) tail position = r254ReadAfterPrefix rest tail position
