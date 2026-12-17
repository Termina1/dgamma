module DGamma.R267ReadRootAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R264ReadRegistrationHead
import DGamma.R264RegistrationRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently invert the exact checked Insert at this physical cut,
||| including pre-absence, tag and the fresh fiber in its own next state.
public export
0 r267ReadRootAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) ->
  (component : Component key value world error) ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (birth : LocatedActionOccurrence (OInsert root Root component) tape) ->
  R264RegistrationRow nameEq keyEq root Root component (locatedTransition birth)
r267ReadRootAt {name} {key} {world} {error} {value} nameEq keyEq root component aligned
    (MkLocatedActionOccurrence _ _ front edge rest request split) =
  r264ReadRegistrationHead nameEq keyEq root Root component edge rest
    (snd (alignedAppendSplit front (MoreTransitions edge rest)
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned))) request
