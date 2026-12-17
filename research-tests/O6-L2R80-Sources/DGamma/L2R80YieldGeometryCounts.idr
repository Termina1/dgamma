module DGamma.L2R80YieldGeometryCounts

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R8NativeWords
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
import DGamma.L2R80FifthYieldGeometry
import DGamma.L2R80RestoredYieldTail

%default total
%unbound_implicits off

||| Count the two prefixes immediately before the Root in the exact
||| adjacent split. This reads the geometry, not an occurrence search or
||| a comparison of the two complete scans.
export
0 yieldGeometryCounts :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (child : Transition (oldFamily actual 0) (segmentState (mixedCut one))) ->
  (0 exact : segmentLeft (mixedCut one) = MoreTransitions child NoTransitions) ->
  (0 label : transitionAction child = OInsert 5 (ChildOf 2) (smallComponent False)) ->
  (transitionCount (appendTransitions (NativeRootPassage.passagePrefix (fifthYieldGeometry one recorded child exact label))
      (MoreTransitions (passageOldCross (fifthYieldGeometry one recorded child exact label)) NoTransitions)) =
      S (transitionCount (passagePrefix (reachedPassage actual))),
   transitionCount (NativeRootPassage.passagePrefix (fifthYieldGeometry one recorded child exact label)) =
      transitionCount (passagePrefix (reachedPassage actual)))
yieldGeometryCounts {actual} one recorded child exact label = (packetPrefixShift (passagePrefix (reachedPassage actual)) child, Refl)
