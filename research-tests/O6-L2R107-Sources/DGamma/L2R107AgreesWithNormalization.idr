module DGamma.L2R107AgreesWithNormalization

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106NormalizeRestricted
import DGamma.L2R106RestrictedNormalization
import DGamma.L2R106SlotFreeIteration
import DGamma.L2R106UnslottedInput
import DGamma.L2R107PathFromSlotFreeIteration
import DGamma.L2R107SelectedPath
import DGamma.L2R107SelectedStep
import DGamma.L2R107SelectedTerminal
import DGamma.L2R107SlotFreeTerminal
import DGamma.L2R107TerminalPathUnique

%default total
%unbound_implicits off

||| Any terminal selected path agrees with the actual R106 result in
||| both its unslotted state and its count, not just its runtime snapshot.
export
0 agreesWithNormalization : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (source : UnslottedInput initialName initialKey initial) ->
  {0 terminal : UnslottedInput initialName initialKey initial} -> {0 count : Nat} ->
  (0 path : SelectedPath ne ke source terminal count) -> (0 stopped : SelectedTerminal ne ke terminal) ->
  (terminal = DPair.fst (normalizeRestricted ne ke source),
    count = DPair.fst (DPair.snd (normalizeRestricted ne ke source)))
agreesWithNormalization ne ke source path stopped = compareResult (normalizeRestricted ne ke source)
  where
    0 compareResult : (0 observed : (reached : UnslottedInput initialName initialKey initial **
        (successes : Nat ** RestrictedNormalization ne ke source reached successes))) ->
      (terminal = DPair.fst observed, count = DPair.fst (DPair.snd observed))
    compareResult (_ ** (_ ** evidence)) = terminalPathUnique path
      (pathFromSlotFreeIteration (retainedRun evidence)) stopped (slotFreeTerminal (retainedRun evidence))
