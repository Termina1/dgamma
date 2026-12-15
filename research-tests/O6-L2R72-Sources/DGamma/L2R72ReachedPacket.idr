module DGamma.L2R72ReachedPacket

import DGamma.Calculus
import DGamma.L2R11OpaqueCore
import DGamma.L2R72PacketStates

%default total
%unbound_implicits off

||| Native replay output for the inherited packet interface. The entry
||| state is fixed by the caller's checked early insertion.
public export
record ReachedPacket (source : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkReachedPacket
  childBorn : SystemState Nat Bool (\_ => Unit) Unit String
  actorOpened : SystemState Nat Bool (\_ => Unit) Unit String
  actorFinished : SystemState Nat Bool (\_ => Unit) Unit String
  childRetired : SystemState Nat Bool (\_ => Unit) Unit String
  childRemoved : SystemState Nat Bool (\_ => Unit) Unit String
  reachedPacket : CoreNativePacket (packetStates source childBorn actorOpened actorFinished childRetired childRemoved)
