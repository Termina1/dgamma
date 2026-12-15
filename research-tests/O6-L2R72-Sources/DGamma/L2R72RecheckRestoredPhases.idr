module DGamma.L2R72RecheckRestoredPhases

import Data.Bool
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail

%default total
%unbound_implicits off

||| Recheck the whole phase scanner for this actual replay. True is only
||| scanner admissibility; it is not the family of ForcedRootPhase or ATTACH.
export
recheckRestoredPhases : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  Dec (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True)
recheckRestoredPhases actual = decEq @{the (DecEq Bool) %search}
  (phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))) True
