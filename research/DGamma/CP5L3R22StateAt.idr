module DGamma.CP5L3R22StateAt

import DGamma.Calculus

%default total
%unbound_implicits off

||| Proof-level readback of a physical cut. Position zero is the initial
||| cut, so the state before an edge has the same coordinate as that edge.
public export
0 l3r22StateAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  Nat -> Transitions initial finalState -> Maybe (SystemState name key value world error)
l3r22StateAt {initial} Z _ = Just initial
l3r22StateAt (S position) NoTransitions = Nothing
l3r22StateAt (S position) (MoreTransitions _ rest) = l3r22StateAt position rest
