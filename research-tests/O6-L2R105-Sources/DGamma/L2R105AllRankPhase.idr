module DGamma.L2R105AllRankPhase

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
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103OriginalGuardsPassed
import DGamma.L2R105AdvanceInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105IterationRankPhase
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| Read the already retained proofs on the native itinerary; no R103
||| execution, scan, or replay is repeated by this erased traversal.
export
0 allRankPhase : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 successes : Nat} ->
  (itinerary : RestrictedIteration ne ke request terminal successes) -> IterationRankPhase itinerary
allRankPhase (IterationStopped _ _ _) = ()
allRankPhase (IterationStep success _ later) = (passedGuards success, snd (snd (retainedCertificate success)), allRankPhase later)
