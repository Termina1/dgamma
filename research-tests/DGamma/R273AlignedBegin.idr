module DGamma.R273AlignedBegin

import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Obtain BeginStep from the aligned native head, not a separately
||| recomputed checked action. The edge and remainder are unchanged.
public export
0 r273AlignedBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {pre, opened, final : SystemState name key value world error} ->
  (edge : Transition pre opened) -> (tail : Transitions opened final) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge tail) ->
  transitionAction edge = LBegin owner -> transitionTag edge = LBeginTag ->
  (opening : BeginStep nameEq keyEq owner pre opened **
    (beginTransition opening = edge, AlignedTransitions name key world error value nameEq keyEq tail))
r273AlignedBegin _ _ (AlignedStep _ _ checked _ rest) Refl Refl = (MkBeginStep checked ** (Refl, rest))
