module DGamma.L2R105TerminalCandidateSlot

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R100ExternalPacketTape
import DGamma.L2R100NativePacketTape
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100ReachedWholeTape
import DGamma.L2R100RelocatedTape
import DGamma.L2R100ReplayedSuffix
import DGamma.L2R101CursorControls
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105OnlyNextSlot
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| Once a run has made at least one successful move, every potential
||| successful candidate on the literal terminal tape has exactly the
||| ordinal tested by the actual terminal trial.
export
0 terminalCandidateSlot : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 successes, other : Nat} ->
  RestrictedIteration ne ke request terminal (S successes) ->
  TrialSuccess ne ke (inputTape terminal) other -> other = inputSlot terminal
terminalCandidateSlot {request}
    (IterationStep (MkTrialSuccess hit five _ run evidence) _ (IterationStopped _ _ _))
    (MkTrialSuccess nextHit nextCut _ nextRun nextEvidence) =
  onlyNextSlot (inputUnique request) hit five run (fst (fst (snd evidence)))
    nextHit nextCut nextRun (fst (fst (snd nextEvidence)))
terminalCandidateSlot (IterationStep _ _ later@(IterationStep _ _ _)) candidate = terminalCandidateSlot later candidate
