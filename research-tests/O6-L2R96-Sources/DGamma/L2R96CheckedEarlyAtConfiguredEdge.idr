module DGamma.L2R96CheckedEarlyAtConfiguredEdge

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketEdgeDictionaries

%default total
%unbound_implicits off

||| Specialize observations on the actual late edge, not its dictionaries
||| in isolation. The observed early state and the original trail stay fixed.
export
0 checkedEarlyAtConfiguredEdge :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  (early : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 evidence :
    (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
       (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth)))
       comp ordinal prior = True,
     checkedApplyAction @{fst (packetEdgeDictionaries (locatedTransition birth))}
       @{snd (packetEdgeDictionaries (locatedTransition birth))} (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early))) ->
  (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
     (fst fixtureDictionaries) (snd fixtureDictionaries) comp ordinal prior = True,
   checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
     (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early))
checkedEarlyAtConfiguredEdge {root} {comp} {ordinal} birth cut old prior early evidence =
  replace {p = observed} (sym (exactLateRoot old)) evidence
  where
    0 observed : Transition (actionBeforeState birth) (actionAfterState birth) -> Type
    observed edge =
      (DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
         (fst (packetEdgeDictionaries edge)) (snd (packetEdgeDictionaries edge)) comp ordinal prior = True,
       checkedApplyAction @{fst (packetEdgeDictionaries edge)} @{snd (packetEdgeDictionaries edge)}
         (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early))
