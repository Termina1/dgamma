module DGamma.L2R112TerminalPayloadOrdinal

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R112NativeInput
import DGamma.L2R112PayloadRun

%default total
%unbound_implicits off

||| The refusal was actually tested at the initial request plus exactly
||| one ordinal per success, even for an outside or initially refused slot.
export
0 terminalPayloadOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {0 initial : SystemState name key value world error} -> {0 source, end : NativeInput initialName initialKey initial} ->
  {0 j, endChild, successes : Nat} -> PayloadRun ne ke owner child source j end endChild successes ->
  endChild + 5 = (j + 5) + successes
terminalPayloadOrdinal {j} (PayloadStopped _ _ _ _) = sym (plusZeroRightNeutral (j + 5))
terminalPayloadOrdinal {j} (PayloadAdvanced {successes} _ _ _ _ _ later) =
  trans (terminalPayloadOrdinal later) (plusSuccRightSucc (j + 5) successes)
