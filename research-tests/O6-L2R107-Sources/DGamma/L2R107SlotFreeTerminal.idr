module DGamma.L2R107SlotFreeTerminal

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess
import DGamma.L2R106RequestAt
import DGamma.L2R106ExcludeAtReached
import DGamma.L2R106NoLiteralSuccess
import DGamma.L2R106SlotFreeIteration
import DGamma.L2R106UnslottedInput
import DGamma.L2R107SelectedStep
import DGamma.L2R107SelectedTerminal
import DGamma.L2R107TerminalFromExclusion

%default total
%unbound_implicits off

||| Includes absence without executing a trial and an actual refusal
||| before any successes, as well as stops after a positive path.
export
0 slotFreeTerminal : {0 ne, initialName : DecEq Nat} -> {0 ke, initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source, reached : UnslottedInput initialName initialKey initial} -> {0 successes : Nat} ->
  (0 itinerary : SlotFreeIteration ne ke source reached successes) -> SelectedTerminal ne ke reached
slotFreeTerminal {ne} {ke} {reached} itinerary = terminalFromExclusion {ne} {ke} {source = reached} (excludeAtReached itinerary)
