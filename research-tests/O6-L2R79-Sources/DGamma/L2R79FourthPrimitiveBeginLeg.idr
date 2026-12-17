module DGamma.L2R79FourthPrimitiveBeginLeg

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R26WordBirth
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R77NativeChainHeadWord
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79TwoBeginControls
import DGamma.L2R79OneBeginControls

import DGamma.L2R18NativePassage
import DGamma.L2R75MixedPacketTape
import DGamma.L2R77MixedRootEdge
import DGamma.L2R79BeginPairPrefix
import DGamma.L2R79BeginOldSplit
import DGamma.L2R79BeginNewSplit
import DGamma.L2R79BeginContinuationWords

import DGamma.L2R70LifecycleInternal
import DGamma.L2R76PrefixAdjacentOrder
import DGamma.L2R79FourthBeginContinuations

import DGamma.L2R5RootCatalog
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R77RankedNativeLex
import DGamma.L2R79BeginPrefixTrail
import DGamma.L2R79BeginPrefixCount
import DGamma.L2R79FourthBeginGeometry
import DGamma.L2R79FourthBeginExternal

%default total
%unbound_implicits off

||| Assemble the fourth native leg only with the strict tested lex result.
||| Geometry, external orchestration, and endpoints are proved independently.
export
0 fourthPrimitiveBeginLeg :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (three : MixedPacketRead actual (FS (FS FZ))) ->
  (two : MixedPacketRead actual (FS FZ)) -> (one : MixedPacketRead actual FZ) ->
  (left : RetainedFinish (mixedCoreRest two)) -> (right : RetainedBeginFinish (mixedCoreRest one)) ->
  (old : Transition (segmentState (mixedCut one)) (segmentState (mixedCut two))) ->
  (0 tailLink : segmentRight (mixedCut one) = MoreTransitions old (segmentRight (mixedCut two))) ->
  (0 label : transitionAction old = LBegin 2) ->
  (0 ranked : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail two) (mixedPacketTrail one) root
    (length (scanRootCatalog 0 (beginPrefixTrail actual (mixedCut one))))) ->
  PrimitivePacketLeg (mixedPacketTrail two) (mixedPacketTrail one) root comp (LBegin 2)
    (transitionCount (passagePrefix (reachedPassage actual)) + 1)
fourthPrimitiveBeginLeg {actual} three two one left right old tailLink label ranked =
  MkPrimitivePacketLeg (fourthBeginGeometry two one left right old tailLink label) (movedRootExact actual) (movedComponentExact actual) Refl
    (beginPrefixCount actual (mixedCut one)) (fourthBeginExternal three two one left right old tailLink label)
    (fst (fourthBeginContinuations three two one left right)) (nativeLex ranked)
