module DGamma.L2R72RestoredForcedPhaseObligation

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R72RestoredPassage

%default total
%unbound_implicits off

||| Open: all forced phases would have to be rebuilt on the actual reached
||| tape. Neither scanner truth nor one real seed release proves the phase
||| shape/ownership/anchor fields for arbitrary later roots. No inhabitant
||| of this specification is registered here.
public export
RestoredForcedPhaseObligation : Type
RestoredForcedPhaseObligation =
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (entry : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)))) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) (catalogOrdinal entry)) ->
  ForcedRootPhase Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) entry
