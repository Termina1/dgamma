module DGamma.L2R79NativePacketBegin

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore

%default total
%unbound_implicits off

||| The second edge of the original checked packet, with its native endpoints.
public export
packetBegin : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  CoreNativePacket states -> Transition (states 1) (states 2)
packetBegin states packet = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (LBegin 2) LBeginTag (beginEdge packet)
