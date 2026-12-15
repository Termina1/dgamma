module DGamma.R268BeforeMeasured

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| The start cut is the occurrence's own prefix, not a reconstruction
||| from its label or from a separately chosen state.
public export
0 r268BeforeMeasured : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {at : Nat} ->
  R239MeasuredSite request tag at tape -> R268NativeCut tape at
r268BeforeMeasured (MkR239MeasuredSite (MkLocatedActionOccurrence start _ front edge tail _ split) ordinal _) =
  MkR268NativeCut start front (MoreTransitions edge tail) ordinal split
