module DGamma.L2R96FurnishedCutExcludesShapeRefusal

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R11OpaqueCore
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PacketStates
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpine
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R96ConfiguredCrossingSpine
import DGamma.L2R96PacketSpineExcludesFailure

%default total
%unbound_implicits off

||| Only the furnished exactCrossing rules out a native shape refusal.
||| No compatibility Boolean or reevaluation is used in this argument.
export
0 furnishedCutExcludesShapeRefusal :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 failure : PacketSpineFailure (Just ChildBirth) (cutSuffix cut)) -> Void
furnishedCutExcludesShapeRefusal birth cut old failure =
  packetSpineExcludesFailure
    (replace {p = PacketSpine (Just ChildBirth)} (exactCrossing old)
      (configuredCrossingSpine
        (packetStates (cutState cut) (oldBorn old) (oldOpened old) (oldFinished old) (oldRetired old) (actionBeforeState birth))
        (originalPacket old)))
    failure
