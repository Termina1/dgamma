module DGamma.R290MemberPosition

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory

%default total
%unbound_implicits off

||| A forward coordinate of one physical incidence. This does not
||| identify incidence proofs or reconstruct one from an arbitrary edge.
public export
0 r290MemberPosition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, a, b : SystemState name key value world error} ->
  {body : Transitions first last} -> {edge : Transition a b} -> OccursIn edge body -> Nat
r290MemberPosition OccursHere = Z
r290MemberPosition (OccursLater later) = S (r290MemberPosition later)
