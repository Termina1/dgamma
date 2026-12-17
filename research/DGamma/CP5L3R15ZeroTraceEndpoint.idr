module DGamma.CP5L3R15ZeroTraceEndpoint

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Equality of endpoint states follows only for a zero-length native trace.
public export
0 l3r15ZeroTraceEndpoint : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> transitionCount trace = 0 -> first = end
l3r15ZeroTraceEndpoint NoTransitions _ = Refl
l3r15ZeroTraceEndpoint (MoreTransitions _ _) Refl impossible
