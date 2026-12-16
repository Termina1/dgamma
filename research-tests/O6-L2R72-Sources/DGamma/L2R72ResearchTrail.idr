module DGamma.L2R72ResearchTrail

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement

%default total
%unbound_implicits off

||| Reify the research scanner's witness on the SAME executable native
||| tape. This is witness conversion, not transport across changed cores.
public export
researchTrail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} -> {0 run : Transitions first last} ->
  DGamma.CP3.AvailabilityTrace name key world error value run ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run
researchTrail (DGamma.CP3.AvailabilityEnd state) = DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state
researchTrail (DGamma.CP3.AvailabilityStep state edge rest tail) =
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep state edge rest (researchTrail tail)
