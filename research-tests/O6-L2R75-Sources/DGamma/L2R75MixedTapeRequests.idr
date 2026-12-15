module DGamma.L2R75MixedTapeRequests

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import Data.Fin
import Data.Maybe
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75NativeRequestsAppend

%default total
%unbound_implicits off

||| This is the entire mixed tape's exact signature: unchanged prefix and
||| packet lead, Root, remaining original packet requests, then the actual
||| restored suffix requests. The equalities use the two separate replays.
export
0 mixedTapeRequests :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> {slot : Fin 4} ->
  (middle : MixedPacketRead actual slot) ->
  nativeRequests (mixedPacketTape middle) =
    (nativeRequests (passagePrefix (reachedPassage actual)) ++ nativeRequests (segmentLeft (mixedCut middle))) ++
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)), OInsertTag) ::
      (nativeRequests (segmentRight (mixedCut middle)) ++ nativeRequests (passageNewSuffix (reachedPassage actual)))
mixedTapeRequests {actual} middle = trans (nativeRequestsAppend
  (appendTransitions (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)))
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag (mixedRootCheck middle))
    (appendTransitions (replayedTape (mixedCoreRest middle)) (replayedTape (mixedSuffix middle)))))
  (cong2 (\lead, tail => lead ++
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)), OInsertTag) :: tail)
    (nativeRequestsAppend (passagePrefix (reachedPassage actual)) (segmentLeft (mixedCut middle)))
    (trans (nativeRequestsAppend (replayedTape (mixedCoreRest middle)) (replayedTape (mixedSuffix middle)))
      (cong2 (++) (replayedRequests (mixedCoreRest middle)) (replayedRequests (mixedSuffix middle)))))
