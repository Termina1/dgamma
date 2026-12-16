module DGamma.L2R77SecondRetireExternal

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R14LocalOperations
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76RemoveDistinct
import DGamma.L2R76RootInsertSnapshot
import DGamma.L2R76NativeChildRemoveSnapshot

import DGamma.L2R2SmallStates
import DGamma.L2R77NativeChildRetireSnapshot
import DGamma.L2R77MixedThreeFresh
import DGamma.L2R77ThreeCutChildFresh
import DGamma.L2R77RetireNeighbors

import DGamma.L2R5Extensional
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76MixedRetiredChild
import DGamma.L2R77RetireLocalSquare

import DGamma.L2R76Child5RemoveInternal
import DGamma.L2R77RetireRemoveSources

import DGamma.L2R76SyncActualSuffixes
import DGamma.L2R77MixedSuffixGrammar
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R77PairedRemoveFrame

import DGamma.L2R76PrefixAdjacentOrder
import DGamma.L2R77Child5RetireInternal
import DGamma.L2R77MixedRootEdge
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77SecondRetireContinuations

%default total
%unbound_implicits off

||| Lift genuine continuation order through the two child Retire skips
||| and the one matched Root; the shared physical prefix is unchanged.
export
0 secondRetireExternal : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {four : MixedPacketRead actual (FS (FS (FS FZ)))} -> {three : MixedPacketRead actual (FS (FS FZ))} ->
  RetireNeighbors four three -> SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape four) (mixedPacketTape three)
secondRetireExternal {actual} {four} {three} neighbors =
  transportBoth (oldNeighborSplit neighbors) (newNeighborSplit neighbors)
    (prefixAdjacentOrder (fst fixtureDictionaries) (retirePairPrefix actual (mixedCut three))
      (oldRetire neighbors) (mixedRootEdge four) (MoreTransitions (oldDrop neighbors) (replayedTape (mixedSuffix four)))
      (mixedRootEdge three) (newRetire neighbors) (MoreTransitions (newDrop neighbors) (replayedTape (mixedSuffix three)))
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      Refl Refl (RootInsertStep Refl) (RootInsertStep Refl)
      (child5RetireInternal (oldRetire neighbors) (oldRetireAction neighbors) (threeCutChildFresh actual (mixedCut three)))
      (child5RetireInternal (newRetire neighbors) (newRetireAction neighbors) (mixedThreeFresh four three))
      (snd (secondRetireContinuations neighbors)))
  where
    0 transportBoth : {left : Transitions first (replayedEnd (mixedSuffix four))} -> {right : Transitions first (replayedEnd (mixedSuffix three))} ->
      (0 eqLeft : left = mixedPacketTape four) -> (0 eqRight : right = mixedPacketTape three) ->
      SameExternalOrchestration (fst fixtureDictionaries) left right ->
      SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape four) (mixedPacketTape three)
    transportBoth {right} eqLeft eqRight same = replace {p = SameExternalOrchestration (fst fixtureDictionaries) (mixedPacketTape four)} eqRight
      (replace {p = \tape => SameExternalOrchestration (fst fixtureDictionaries) tape right} eqLeft same)
