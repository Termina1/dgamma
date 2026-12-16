module DGamma.L2R106PositiveReachedChecks

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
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
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| Unlike a zero-step stop, a positive itinerary owns positive checks
||| on the literal final tape and endpoint, from its last R102 certificate.
export
0 positiveReachedChecks : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 previous : Nat} ->
  RestrictedIteration ne ke request terminal (S previous) ->
  ((checkName : DecEq Nat) -> (checkKey : DecEq Bool) ->
    registryWellFormed @{checkName} @{checkKey} (inputDestination terminal) = True,
    phaseScanOk ne ke (nativeTrailOfChain (inputTape terminal)) = True)
positiveReachedChecks (IterationStep (MkTrialSuccess _ _ _ run certificate) _ (IterationStopped _ _ _)) =
  (suffixDestinationValid (relocatedSuffix run), reachedPhaseScan (snd (snd certificate)))
positiveReachedChecks (IterationStep _ _ later@(IterationStep _ _ _)) = positiveReachedChecks later
