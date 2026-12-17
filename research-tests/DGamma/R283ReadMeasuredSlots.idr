module DGamma.R283ReadMeasuredSlots

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Distinguish the wrong control slot from the wrong next-right slot.
||| A geometry mismatch is not a native causal refusal. No equality or
||| search on raw action labels is used to decide physical coordinates.
public export
0 r283ReadMeasuredSlots :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {leftAction, rightAction : Action name key value world error} ->
  (natEq : DecEq Nat) -> (p : Nat) ->
  (left : LocatedActionOccurrence leftAction tape) ->
  (right : LocatedActionOccurrence rightAction tape) ->
  Either (Either (Not (locatedActionOrdinal left = p))
    (locatedActionOrdinal left = p, Not (locatedActionOrdinal right = S p)))
    (locatedActionOrdinal left = p, locatedActionOrdinal right = S p)
r283ReadMeasuredSlots natEq p left right =
  case decEq @{natEq} (locatedActionOrdinal left) p of
    No wrongLeft => Left (Left wrongLeft)
    Yes leftAt => case decEq @{natEq} (locatedActionOrdinal right) (S p) of
      No wrongRight => Left (Right (leftAt, wrongRight))
      Yes rightAt => Right (leftAt, rightAt)
