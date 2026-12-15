module DGamma.L2R76NativePacketRemove

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore

%default total
%unbound_implicits off

||| The actual last edge packaged by the native packet, preserving both
||| state indices and the evaluator evidence used in the five-edge spine.
public export
packetRemove : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  CoreNativePacket states -> Transition (states 4) (states 5)
packetRemove states packet = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (ORemove 5) ORemoveTag (removeEdge packet)
