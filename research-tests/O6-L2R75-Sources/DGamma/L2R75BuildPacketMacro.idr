module DGamma.L2R75BuildPacketMacro

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6Iteration
import DGamma.L2R8CoreContract
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativePacketExchange
import DGamma.L2R72RestoredExternal
import DGamma.L2R75ExactPacketExchange
import DGamma.L2R75ExchangeRootSlots
import DGamma.L2R75ExchangeCoreSlots
import DGamma.L2R75MacroEndpointFromFrames
import DGamma.L2R75PacketMacroMove

%default total
%unbound_implicits off

||| One macro of width five. Neither whole scanner truth nor any intermediate
||| tape is a premise or consequence of this construction.
export
0 buildPacketMacro :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> PacketMacroMove actual
buildPacketMacro actual = MkPacketMacroMove (exactPacketExchange actual)
  (exchangeRootSlots actual) (exchangeCoreSlots actual) (restoredExternal actual) (macroEndpointFromFrames actual)
