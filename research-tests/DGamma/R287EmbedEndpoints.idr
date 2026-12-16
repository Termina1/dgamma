module DGamma.R287EmbedEndpoints

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R266EmbedOccurrence

%default total
%unbound_implicits off

||| The existing exact occurrence lift changes only prefix and suffix;
||| both boundary states of its actual native edge remain unchanged.
public export
0 r287EmbedEndpoints :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, first, last, final : SystemState name key value world error} ->
  (whole : Transitions initial final) -> (front : Transitions initial first) ->
  (segment : Transitions first last) -> (outside : Transitions last final) ->
  (exact : appendTransitions front (appendTransitions segment outside) = whole) ->
  {request : Action name key value world error} -> (local : LocatedActionOccurrence request segment) ->
  (actionBeforeState (DPair.fst (r266EmbedOccurrence whole front segment outside exact local)) = actionBeforeState local,
   actionAfterState (DPair.fst (r266EmbedOccurrence whole front segment outside exact local)) = actionAfterState local)
r287EmbedEndpoints _ _ _ _ _ (MkLocatedActionOccurrence _ _ _ _ _ _ _) = (Refl, Refl)
