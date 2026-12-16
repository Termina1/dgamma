module DGamma.L2R96UniqueAtOriginalLateEdge

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries

%default total
%unbound_implicits off

||| Pass the furnished insertion uniqueness on the same original run to
||| the native consumer, using the exact Fired index of the late birth.
export
0 uniqueAtOriginalLateEdge :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) run) ->
  UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) run
uniqueAtOriginalLateEdge {run} birth cut old unique =
  replace {p = atEdge} (exactLateRoot old) unique
  where
    0 atEdge : Transition (actionBeforeState birth) (actionAfterState birth) -> Type
    atEdge edge = UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
      (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge)) run
