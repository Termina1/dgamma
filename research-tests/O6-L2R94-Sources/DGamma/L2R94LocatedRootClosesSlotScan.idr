module DGamma.L2R94LocatedRootClosesSlotScan

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32ProductionCut
import DGamma.L2R71ProductionCutReadback
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93NativeLateRootPermission
import DGamma.L2R93ProductionScreenFacts
import DGamma.L2R93FactsGiveProductionScreen
import DGamma.L2R94SlotInput
import DGamma.L2R94SlotScanSpine
import DGamma.L2R94InterpretSlotScan

%default total
%unbound_implicits off

||| Close the frame interpretation with the actual located Root's guard.
||| The production decision is on the physical cut's own availability trail.
export
0 locatedRootClosesSlotScan : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {0 ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 spine : SlotScanSpine (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) comp (Just ChildBirth) (cutTrail cut) BirthInput) ->
  DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth))) comp 0 (cutTrail cut) = True
locatedRootClosesSlotScan {root} {comp} birth cut spine =
  trans (productionCutReadback (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) comp (cutTrail cut) 0)
    (interpretSlotScan (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth)))
      comp {tape = cutSuffix cut} {trail = cutTrail cut} _ spine
      (nativeLateRootPermission root comp (locatedTransition birth) (locatedAction birth))
      (\_, facts => factsGiveProductionScreen (fst (packetEdgeDictionaries (locatedTransition birth)))
        (snd (packetEdgeDictionaries (locatedTransition birth))) comp facts))
