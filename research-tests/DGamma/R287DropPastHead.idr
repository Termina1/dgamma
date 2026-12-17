module DGamma.R287DropPastHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R264DropTape

%default total
%unbound_implicits off

||| Drop the physical prefix and its next native edge, retaining the
||| exact dependent cut (including the entire suffix at that cut).
public export
0 r287DropPastHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, afterState, final : SystemState name key value world error} ->
  (front : Transitions first before) -> (head : Transition before afterState) ->
  (tail : Transitions afterState final) ->
  r264DropTape (S (transitionCount front)) (appendTransitions front (MoreTransitions head tail)) = (afterState ** tail)
r287DropPastHead NoTransitions _ _ = Refl
r287DropPastHead (MoreTransitions _ rest) head tail = r287DropPastHead rest head tail
