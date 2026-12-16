module DGamma.L2R105SuccessAsResult

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103CandidateExecution
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| Re-express a stored success as the exact R103 constructor. There is
||| no evaluator call; the guards and certificate are the originals.
public export
0 successAsResult : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 slot : Nat} ->
  (original : Transitions a z) -> TrialSuccess ne ke original slot -> PhysicalDiscoveryResult ne ke original slot
successAsResult original (MkTrialSuccess hit five passed run evidence) =
  CandidateTried original hit five passed (Right (Element run evidence))
