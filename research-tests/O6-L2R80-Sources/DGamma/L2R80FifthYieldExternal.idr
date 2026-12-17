module DGamma.L2R80FifthYieldExternal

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
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R18NativePassage
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76PrefixAdjacentOrder
import DGamma.L2R77MixedRootEdge
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80RestoredYieldTail
import DGamma.L2R80YieldContinuations
import DGamma.L2R80FifthYieldGeometry

%default total
%unbound_implicits off

||| Skip the two actual yielded Child inserts (each is internal) and
||| match the identical external Root at the shared pre-core boundary.
export
0 fifthYieldExternal :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (child : Transition (oldFamily actual 0) (segmentState (mixedCut one))) ->
  (0 exact : segmentLeft (mixedCut one) = MoreTransitions child NoTransitions) ->
  (0 label : transitionAction child = OInsert 5 (ChildOf 2) (smallComponent False)) ->
  SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape one)
    (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
fifthYieldExternal {actual} one recorded child exact label =
  transportBoth (passageOldSplit geometry) (passageNewSplit geometry)
    (prefixAdjacentOrder (fst fixtureDictionaries) (NativeRootPassage.passagePrefix geometry)
      (passageOldCross geometry) (passageOldRoot geometry) (passageOldTail geometry)
      (passageNewRoot geometry) (passageNewCross geometry) (passageNewTail geometry)
      (OInsert (NativeRootPassage.passageRoot geometry) Root (NativeRootPassage.passageComponent geometry))
      (passageOldRootAction geometry) (passageNewRootAction geometry)
      (RootInsertStep (passageOldRootAction geometry)) (RootInsertStep (passageNewRootAction geometry))
      (internalYield (passageOldCross geometry) (passageOldCrossAction geometry))
      (internalYield (passageNewCross geometry) (passageNewCrossAction geometry)) (snd (yieldContinuations one recorded)))
  where
    0 geometry : NativeRootPassage Nat Bool Unit String (\_ => Unit) (mixedPacketTape one)
      (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
    geometry = fifthYieldGeometry one recorded child exact label

    0 internalYield : {a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
      (0 action : transitionAction edge = OInsert 5 (ChildOf 2) (smallComponent False)) ->
      Not (RootOrchestrationStep (fst fixtureDictionaries) edge)
    internalYield {a} edge action external = case trans
      (sym (cong (phaseActionOwner (fst fixtureDictionaries) a) action))
      (rootInputHasNoPhaseOwner (fst fixtureDictionaries) edge external) of Refl impossible

    0 transportBoth : {l : Transitions first (replayedEnd (mixedSuffix one))} -> {r : Transitions first newEnd} ->
      (0 eqLeft : l = mixedPacketTape one) ->
      (0 eqRight : r = restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual)) ->
      SameExternalOrchestration (fst fixtureDictionaries) l r ->
      SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape one)
        (restoredPacketTape (oldFamily actual) (newFamily actual) (reachedPassage actual))
    transportBoth {r} eqLeft eqRight same = replace
      {p = SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape one)} eqRight
      (replace {p = \tape => SameExternalOrchestration (fst fixtureDictionaries) tape r} eqLeft same)
