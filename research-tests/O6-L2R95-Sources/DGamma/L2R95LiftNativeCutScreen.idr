module DGamma.L2R95LiftNativeCutScreen

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R71ProductionCutReadback
import DGamma.L2R72PhysicalCut
import DGamma.L2R92PositiveScreenAtPhysicalCut
import DGamma.L2R93PacketEdgeDictionaries

%default total
%unbound_implicits off

||| Lift the native zero-offset decision along this cut's original split,
||| with the dictionaries of the original located Root on both sides.
export
0 liftNativeCutScreen : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions a z} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  (0 zeroPositive : DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth)))
    comp 0 (cutTrail cut) = True) ->
  DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
    (fst (packetEdgeDictionaries (locatedTransition birth))) (snd (packetEdgeDictionaries (locatedTransition birth)))
    comp ordinal prior = True
liftNativeCutScreen {comp} birth cut prior zeroPositive =
  positiveScreenAtPhysicalCut (fst (packetEdgeDictionaries (locatedTransition birth)))
    (snd (packetEdgeDictionaries (locatedTransition birth))) comp cut prior
    (trans (sym (productionCutReadback (fst (packetEdgeDictionaries (locatedTransition birth)))
      (snd (packetEdgeDictionaries (locatedTransition birth))) comp (cutTrail cut) 0)) zeroPositive)
