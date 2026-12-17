module DGamma.L2R77NativePacketRetire

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore

%default total
%unbound_implicits off

||| The actual fourth edge packaged by the native packet, preserving both
||| state indices and the evaluator evidence used in the five-edge spine.
public export
packetRetire : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  CoreNativePacket states -> Transition (states 3) (states 4)
packetRetire states packet = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (ORetire 5) ORetireTag (retireEdge packet)
