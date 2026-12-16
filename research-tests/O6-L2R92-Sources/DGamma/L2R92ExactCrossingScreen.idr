module DGamma.L2R92ExactCrossingScreen

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R32ProductionCut
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PacketStates
import DGamma.L2R72PhysicalCut
import DGamma.L2R92OriginalPacketNonRoot
import DGamma.L2R92OriginalPacketPermissions
import DGamma.L2R92PacketProductionScreen

%default total
%unbound_implicits off

||| The assembled old packet is the suffix of this literal cut by
||| exactCrossing. Transport only the scanner observation along that equality.
export
0 exactCrossingScreen :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) comp 0
    (productionTape (cutSuffix cut)) = True
exactCrossingScreen {comp} birth cut old = trans (sym (cong readCrossing (exactCrossing old)))
  (packetProductionScreen (packetStates (cutState cut) (oldBorn old) (oldOpened old) (oldFinished old)
    (oldRetired old) (actionBeforeState birth)) (originalPacket old) comp (originalPacketPermissions birth cut old)
    (originalPacketNonRoot (packetStates (cutState cut) (oldBorn old) (oldOpened old) (oldFinished old)
      (oldRetired old) (actionBeforeState birth)) (originalPacket old)))
  where
    0 readCrossing : Transitions (cutState cut) (actionBeforeState birth) -> Bool
    readCrossing history = DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries)
      (snd fixtureDictionaries) comp 0 (productionTape history)
