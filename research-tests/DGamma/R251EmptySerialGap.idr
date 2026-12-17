module DGamma.R251EmptySerialGap

import DGamma.Calculus
import DGamma.R251SerialGap

%default total
%unbound_implicits off

||| The current cursor already is the next selected cursor.
public export
0 r251EmptySerialGap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, cursor : SystemState name key value world error} ->
  (prior : Transitions initial cursor) ->
  R251SerialGap name key world error value prior prior
r251EmptySerialGap prior = R251Gap NoTransitions (rightIdentity prior)
  where
    0 rightIdentity : {from, to : SystemState name key value world error} ->
      (spine : Transitions from to) -> appendTransitions spine NoTransitions = spine
    rightIdentity NoTransitions = Refl
    rightIdentity (MoreTransitions edge rest) = cong (MoreTransitions edge) (rightIdentity rest)
