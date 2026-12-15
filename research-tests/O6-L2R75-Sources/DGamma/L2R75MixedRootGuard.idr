module DGamma.L2R75MixedRootGuard

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R32NativeBarriers

%default total
%unbound_implicits off

||| Real checked insertion implies production declaration freedom at this
||| exact reached mixed cut. Separately, `mixedAbsent` keeps name freshness.
||| This is neither a phase check nor the full earlier-cut placement screen.
export
0 mixedRootGuard :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
  (middle : MixedPacketRead actual slot) ->
  DGamma.CP3.rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries)
    (passageComponent (reachedPassage actual)) (segmentState (mixedCut middle)) = True
mixedRootGuard {actual} middle = fst (nativeProductionRootGuard (fst fixtureDictionaries) (snd fixtureDictionaries)
  (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))
  (segmentState (mixedCut middle)) (mixedInserted middle) OInsertTag (mixedRootCheck middle))
