module DGamma.L2R103ResearchTrailAgrees

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R26WordBirth
import DGamma.L2R72ResearchTrail

%default total
%unbound_implicits off

||| The runtime research witness is built from the production witness.
||| This erased agreement is only for transporting scanner propositions.
export
0 researchTrailAgrees : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} -> (run : Transitions first last) ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value run) ->
  researchTrail trail = nativeTrailOfChain run
researchTrailAgrees NoTransitions (DGamma.CP3.AvailabilityEnd state) = Refl
researchTrailAgrees (MoreTransitions _ rest) (DGamma.CP3.AvailabilityStep source edge _ later) =
  cong (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source edge rest)
    (researchTrailAgrees rest later)
