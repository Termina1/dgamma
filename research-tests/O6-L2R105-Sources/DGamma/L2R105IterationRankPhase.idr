module DGamma.L2R105IterationRankPhase

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103OriginalGuardsPassed
import DGamma.L2R105AdvanceInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| For each actual success expose the original phase/forcing proof and
||| the exact ranked R101 theorem (including the reached phase law).
||| The terminal non-success contributes no assertion of acceptance.
public export
0 IterationRankPhase : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 successes : Nat} ->
  RestrictedIteration ne ke request terminal successes -> Type
IterationRankPhase (IterationStopped _ _ _) = Unit
IterationRankPhase {ne} {ke} {request} (IterationStep success _ later) =
  (OriginalGuardsPassed ne ke (inputTape request) (locatedActionOrdinal (rootOccurrence (successfulBirth success))),
    LiteralRankedRelocation ne ke (inputTape request) (rootOccurrence (successfulBirth success))
      (predecessorOrdinal (successfulCut success)) (observedCut (successfulCut success)) (actualRelocation success),
    IterationRankPhase later)
