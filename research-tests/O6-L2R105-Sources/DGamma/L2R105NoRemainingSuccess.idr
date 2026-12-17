module DGamma.L2R105NoRemainingSuccess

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
import DGamma.L2R105TerminalCandidateSlot
import DGamma.L2R105TerminalRejection
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| After a positive run, no ordinal on the terminal input can give an
||| actual successful R103 result with these same decisions and this same
||| trail. This excludes no candidate on a different tape or trial input,
||| and says nothing about an initial zero-success run.
export
0 noRemainingSuccess : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 successes : Nat} ->
  (itinerary : RestrictedIteration ne ke request terminal (S successes)) ->
  (other : Nat) -> (candidate : TrialSuccess ne ke (inputTape terminal) other) ->
  (0 actual : runInput ne ke (retargetInput terminal other) = successAsResult (inputTape terminal) candidate) -> Void
noRemainingSuccess {ne} {ke} {terminal} itinerary other candidate actual =
  refute candidate (replace {p = \answer => RejectedDiscovery answer} actual otherRejected)
  where
    0 sameRejected : RejectedDiscovery (runInput ne ke (retargetInput terminal (inputSlot terminal)))
    sameRejected = replace {p = \request => RejectedDiscovery (runInput ne ke request)}
      (sym (retargetSame terminal)) (terminalRejection itinerary)

    0 otherRejected : RejectedDiscovery (runInput ne ke (retargetInput terminal other))
    otherRejected = replace {p = \slot => RejectedDiscovery (runInput ne ke (retargetInput terminal slot))}
      (sym (terminalCandidateSlot itinerary candidate)) sameRejected

    0 refute : (suspect : TrialSuccess ne ke (inputTape terminal) other) ->
      RejectedDiscovery (successAsResult (inputTape terminal) suspect) -> Void
    refute (MkTrialSuccess _ _ _ _ _) rejected = rejected
