module DGamma.R268AfterMeasured

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R239PhysicalTail
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| Cut immediately after the measured native cell. For the pending root,
||| this is the starting cut of the surviving owner residue.
public export
0 r268AfterMeasured : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  R239MeasuredSite request tag at tape -> R268NativeCut tape (S at)
r268AfterMeasured (MkR239MeasuredSite (MkLocatedActionOccurrence _ next front edge tail _ split) ordinal _) =
  MkR268NativeCut next (appendTransitions front (MoreTransitions edge NoTransitions)) tail
    (trans (transitionPrefixLength front edge) (cong S ordinal))
    (trans (appendTransitionsAssociative front (MoreTransitions edge NoTransitions) tail) split)
