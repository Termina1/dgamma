module DGamma.L2R80FifthYieldGeometry

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R18NativePassage
import DGamma.L2R26WordBirth
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80MixedYieldSplit
import DGamma.L2R80RestoredYieldSplit
import DGamma.L2R80RestoredYieldTail
import DGamma.L2R80YieldContinuationWords

%default total
%unbound_implicits off

||| The actual k=1 Child/Root and the literal restored Root/Child
||| occupy adjacent slots at the common pre-core prefix.
public export
0 fifthYieldGeometry :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (child : Transition (oldFamily actual 0) (segmentState (mixedCut one))) ->
  (0 exact : segmentLeft (mixedCut one) = MoreTransitions child NoTransitions) ->
  (0 label : transitionAction child = OInsert 5 (ChildOf 2) (smallComponent False)) ->
  NativeRootPassage Nat Bool Unit String (\_ => Unit) (mixedPacketTape one)
    (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
fifthYieldGeometry {actual} one recorded child exact label =
  MkNativeRootPassage (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual))
    (OInsert 5 (ChildOf 2) (smallComponent False)) (oldFamily actual 0) (segmentState (mixedCut one))
    (mixedInserted one) (newFamily actual 0) (newFamily actual 1) (passagePrefix (reachedPassage actual))
    child (mixedRootEdge one)
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag
      (passageEarlyRoot (reachedPassage actual)))
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 5 (ChildOf 2) (smallComponent False)) OInsertTag (insertEdge (passageNewPacket (reachedPassage actual))))
    (appendTransitions (replayedTape (mixedCoreRest one)) (replayedTape (mixedSuffix one))) (restoredYieldTail actual)
    (nativeTrailOfChain (appendTransitions (replayedTape (mixedCoreRest one)) (replayedTape (mixedSuffix one))))
    (nativeTrailOfChain (restoredYieldTail actual)) label Refl Refl Refl
    (mixedYieldSplit one child exact) (restoredYieldSplit actual) (yieldContinuationWords one recorded)
