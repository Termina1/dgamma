module DGamma.L2R106ExcludeAfterTrial

import Data.DPair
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
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100OriginalSuffixRefusal
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103CandidateExecution
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105RetargetInput
import DGamma.L2R105RetargetSame
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TerminalRejection
import DGamma.L2R105TrialSuccess
import DGamma.L2R106FoundFive
import DGamma.L2R106UnslottedInput
import DGamma.L2R106RequestAt
import DGamma.L2R106WithoutSlot
import DGamma.L2R106UnslottedRetarget
import DGamma.L2R106SoleTerminalSlot
import DGamma.L2R106NoLiteralSuccess

%default total
%unbound_implicits off

||| For a tested itinerary, an alleged literal success pins the input to
||| the exact one whose already-retained answer is a non-success.
export
0 excludeAfterTrial : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (source : UnslottedInput initialName initialKey initial) -> (j : Nat) ->
  (0 anchor : FoundFive (checkedTape source) j) ->
  {0 terminal : DiscoveryInput initialName initialKey initial} -> {0 successes : Nat} ->
  RestrictedIteration ne ke (requestAt source (j + 5)) terminal successes ->
  NoLiteralSuccess ne ke (withoutSlot terminal)
excludeAfterTrial {ne} {ke} source j anchor {terminal} itinerary other candidate readback =
  refute candidate (replace {p = \answer => RejectedDiscovery answer} readback rejected)
  where
    0 sameInput : requestAt (withoutSlot terminal) other = terminal
    sameInput = trans (unslottedRetarget terminal other)
      (trans (cong (retargetInput terminal) (soleTerminalSlot source j anchor itinerary candidate))
        (retargetSame terminal))

    0 rejected : RejectedDiscovery (runInput ne ke (requestAt (withoutSlot terminal) other))
    rejected = replace {p = \request => RejectedDiscovery (runInput ne ke request)}
      (sym sameInput) (terminalRejection itinerary)

    0 refute : (suspect : TrialSuccess ne ke (inputTape terminal) other) ->
      RejectedDiscovery (successAsResult (inputTape terminal) suspect) -> Void
    refute (MkTrialSuccess _ _ _ _ _) impossibleEvidence = impossibleEvidence
