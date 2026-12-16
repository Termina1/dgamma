module DGamma.L2R107TerminalFromExclusion

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess
import DGamma.L2R106NoLiteralSuccess
import DGamma.L2R106RequestAt
import DGamma.L2R106UnslottedInput
import DGamma.L2R107SelectedStep
import DGamma.L2R107SelectedTerminal

%default total
%unbound_implicits off

||| Invert an alleged outgoing step and apply the exclusion to its own
||| ordinal, successful result and literal readback.
export
0 terminalFromExclusion : {0 ne, initialName : DecEq Nat} -> {0 ke, initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 source : UnslottedInput initialName initialKey initial} ->
  (0 excludes : NoLiteralSuccess ne ke source) -> SelectedTerminal ne ke source
terminalFromExclusion excludes {ordinal} (LiteralStep success literal) = excludes ordinal success literal
