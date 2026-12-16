module DGamma.L2R107AllSelectedAccessible

import Control.WellFounded
import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R106IterateFromRawFive
import DGamma.L2R106SlotFreeIteration
import DGamma.L2R106UnslottedInput
import DGamma.L2R107AccessFromTerminalPath
import DGamma.L2R107PathFromSlotFreeIteration
import DGamma.L2R107SelectedPath
import DGamma.L2R107SelectedStep
import DGamma.L2R107SelectedSuccessor
import DGamma.L2R107SelectedTerminal
import DGamma.L2R107SlotFreeTerminal

%default total
%unbound_implicits off

||| Well-founded forward execution for every input of this selected
||| engine, under the exact supplied decisions and initial premises.
export
0 allSelectedAccessible : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (source : UnslottedInput initialName initialKey initial) -> Accessible (SelectedSuccessor ne ke) source
allSelectedAccessible ne ke source = case iterateFromRawFive ne ke source of
  (_ ** (_ ** itinerary)) => accessFromTerminalPath (pathFromSlotFreeIteration itinerary) (slotFreeTerminal itinerary)
