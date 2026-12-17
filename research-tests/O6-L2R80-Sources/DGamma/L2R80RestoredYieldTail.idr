module DGamma.L2R80RestoredYieldTail

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R76NativePacketRemove
import DGamma.L2R77NativePacketRetire
import DGamma.L2R78NativePacketFinish
import DGamma.L2R79NativePacketBegin

%default total
%unbound_implicits off

||| Literal k=0 continuation after the crossed pair. Every control is
||| the matching checked R72 restored edge, followed by its actual suffix.
public export
restoredYieldTail :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> Transitions (newFamily actual 1) newEnd
restoredYieldTail actual = MoreTransitions (packetBegin (newFamily actual) (passageNewPacket (reachedPassage actual)))
  (MoreTransitions (packetFinish (newFamily actual) (passageNewPacket (reachedPassage actual)))
    (MoreTransitions (packetRetire (newFamily actual) (passageNewPacket (reachedPassage actual)))
      (MoreTransitions (packetRemove (newFamily actual) (passageNewPacket (reachedPassage actual)))
        (passageNewSuffix (reachedPassage actual)))))
