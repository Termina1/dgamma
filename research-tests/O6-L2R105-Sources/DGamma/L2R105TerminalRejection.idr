module DGamma.L2R105TerminalRejection

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105AdvanceInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105RunInput

%default total
%unbound_implicits off

||| The terminal input is classified by the stored literal stop. This
||| proof reads the result equation; it does not call the terminal trial.
export
0 terminalRejection : {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 request, terminal : DiscoveryInput initialName initialKey initial} -> {0 successes : Nat} ->
  RestrictedIteration ne ke request terminal successes -> RejectedDiscovery (runInput ne ke terminal)
terminalRejection (IterationStopped _ rejected literal) =
  replace {p = \answer => RejectedDiscovery answer} (sym literal) rejected
terminalRejection (IterationStep _ _ later) = terminalRejection later
