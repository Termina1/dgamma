module DGamma.L2R100ExternalPacketTape

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R100NativePacketTape

%default total
%unbound_implicits off

||| One reached packet tape, with original and reached physical geometry
||| and a source-aware external-order splice on exactly these segments.
public export
record ExternalPacketTape (ne : DecEq Nat) (ke : DecEq Bool) (root : Nat)
    (moving, child : Component Bool (\_ => Unit) Unit String)
    {0 a, z, late : SystemState Nat Bool (\_ => Unit) Unit String}
    (0 oldCore : Transitions a z) (0 oldRoot : Transition z late) where
  constructor MkExternalPacketTape
  physicalPacket : NativePacketTape ne ke root moving child a late
  0 originalCoreWidth : transitionCount oldCore = 5
  0 reachedPacketWidth : transitionCount (reachedSegment physicalPacket) = 6
  0 localEarlyRoot : LocatedActionOccurrence (OInsert root Root moving) (reachedSegment physicalPacket)
  0 localRemove : LocatedActionOccurrence (ORemove 5) (reachedSegment physicalPacket)
  0 localEarlyOrdinal : locatedActionOrdinal localEarlyRoot = 0
  0 localRemoveOrdinal : locatedActionOrdinal localRemove = 5
  0 externalPacketSplice : (observe : DecEq Nat) ->
    {0 oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
    (oldSuffix : Transitions late oldEnd) -> (newSuffix : Transitions (removalState physicalPacket) newEnd) ->
    SameExternalOrchestration observe oldSuffix newSuffix ->
    SameExternalOrchestration observe (appendTransitions oldCore (MoreTransitions oldRoot oldSuffix))
      (appendTransitions (reachedSegment physicalPacket) newSuffix)
