module DGamma.R251SerialAppendCount

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Cardinality of a native stitch, with no operational-replay imports.
public export
0 r251SerialAppendCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, last : SystemState name key value world error} ->
  (prior : Transitions first mid) -> (later : Transitions mid last) ->
  transitionCount (appendTransitions prior later) = transitionCount prior + transitionCount later
r251SerialAppendCount NoTransitions later = Refl
r251SerialAppendCount (MoreTransitions edge rest) later = cong S (r251SerialAppendCount rest later)
