module DGamma.R264DropAtJoin

import DGamma.Calculus
import DGamma.CP3
import DGamma.R264DropTape

%default total
%unbound_implicits off

||| Dropping the width of the left operand recovers the exact right
||| operand, including its dependent initial state.
public export
0 r264DropAtJoin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, final : SystemState name key value world error} ->
  (front : Transitions first middle) -> (tail : Transitions middle final) ->
  r264DropTape (transitionCount front) (appendTransitions front tail) = (middle ** tail)
r264DropAtJoin NoTransitions tail = Refl
r264DropAtJoin (MoreTransitions _ rest) tail = r264DropAtJoin rest tail
