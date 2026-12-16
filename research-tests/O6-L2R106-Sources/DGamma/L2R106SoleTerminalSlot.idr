module DGamma.L2R106SoleTerminalSlot

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105AdvanceInput
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105TerminalCandidateSlot
import DGamma.L2R105TrialSuccess
import DGamma.L2R106FoundFive
import DGamma.L2R106UnslottedInput
import DGamma.L2R106RequestAt
import DGamma.L2R106SuccessOnlyCandidate

%default total
%unbound_implicits off

||| On a tested itinerary, either the original search (zero successes)
||| or the last actual relocation pins the sole possible terminal slot.
export
0 soleTerminalSlot : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (source : UnslottedInput initialName initialKey initial) -> (j : Nat) ->
  (0 anchor : FoundFive (checkedTape source) j) ->
  {0 terminal : DiscoveryInput initialName initialKey initial} -> {0 successes, other : Nat} ->
  RestrictedIteration ne ke (requestAt source (j + 5)) terminal successes ->
  TrialSuccess ne ke (inputTape terminal) other -> other = inputSlot terminal
soleTerminalSlot source j anchor (IterationStopped _ _ _) candidate =
  successOnlyCandidate (tapeUnique source) anchor candidate
soleTerminalSlot source j anchor itinerary@(IterationStep _ _ _) candidate = terminalCandidateSlot itinerary candidate
