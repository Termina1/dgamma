module DGamma.L2R89SameOriginalScannerTrail

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R32PrefixCausality
import DGamma.L2R72ResearchTrail
import DGamma.L2R72RestoredPassage
import DGamma.L2R75OriginalMacroTrail

%default total
%unbound_implicits off

||| Both scanner witnesses are indexed by the same literal original
||| native tape. The R75 side uses R72's originalTapeExact; canonical
||| reification identifies witnesses without comparing replay states.
export
0 sameOriginalScannerTrail :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (native : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
  researchTrail native = originalMacroTrail actual
sameOriginalScannerTrail actual native = trans (nativeResearchTapeExact (researchTrail native))
  (sym (nativeResearchTapeExact (originalMacroTrail actual)))
