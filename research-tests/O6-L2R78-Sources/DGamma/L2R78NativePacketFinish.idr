module DGamma.L2R78NativePacketFinish

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore

%default total
%unbound_implicits off

||| The third edge of the original checked packet, with its native endpoints.
public export
packetFinish : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  CoreNativePacket states -> Transition (states 2) (states 3)
packetFinish states packet = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (LAdvance 2) LFinishTag (finishEdge packet)
