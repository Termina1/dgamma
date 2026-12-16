module DGamma.L2R74ReleaseGuardFalse

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan

%default total
%unbound_implicits off

||| Lifted cursor predicate: the prefix and final state do not enter the
||| guard itself. One predicate is shared by all suffix cursor positions.
public export
ReleaseGuardFalse : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> Component key value world error ->
  {initial, before, after : SystemState name key value world error} ->
  Transitions initial before -> Transition before after -> Type
ReleaseGuardFalse ne ke seed {before} _ edge =
  ownChildReleaseStep ne ke seed before (transitionAction edge) = False
