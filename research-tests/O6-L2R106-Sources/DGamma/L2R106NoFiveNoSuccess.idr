module DGamma.L2R106NoFiveNoSuccess

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R105TrialSuccess
import DGamma.L2R106FoundFive
import DGamma.L2R106NoRawFive
import DGamma.L2R106SuccessFiveSite

%default total
%unbound_implicits off

||| Historical absence excludes any certified success, even before using
||| its stronger literal R103 input equation.
export
0 noFiveNoSuccess : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {0 slot : Nat} -> {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  (0 absent : NoRawFive tape) -> TrialSuccess ne ke tape slot -> Void
noFiveNoSuccess absent success = refute absent (successFiveSite success)
  where
    0 refute : NoRawFive tape -> FoundFive tape (predecessorOrdinal (successfulCut success)) -> Void
    refute noSite actual = noSite (fiveParent actual) (fivePayload actual) (fiveSite actual)
