module DGamma.L2R77SecondRetireContinuations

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

%default total
%unbound_implicits off

||| First discharge both physical child Remove heads. Only then fold the
||| separate actual Root/Retire suffixes, preserving their external word.
export
0 secondRetireContinuations : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {four : MixedPacketRead actual (FS (FS (FS FZ)))} -> {three : MixedPacketRead actual (FS (FS FZ))} ->
  (neighbors : RetireNeighbors four three) ->
  (RegistryExtensional Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries)
      (replayedEnd (mixedSuffix four)) (replayedEnd (mixedSuffix three)),
   SameExternalOrchestration (fst fixtureDictionaries)
     (MoreTransitions (oldDrop neighbors) (replayedTape (mixedSuffix four)))
     (MoreTransitions (newDrop neighbors) (replayedTape (mixedSuffix three))))
secondRetireContinuations {four} {three} neighbors = case pairedRemoveFrame neighbors of
  (same, leftInternal, rightInternal) => case syncActualSuffixes (fst fixtureDictionaries)
    (replayedTape (mixedSuffix four)) (replayedTape (mixedSuffix three))
    (mixedSuffixGrammar four) (mixedSuffixRequestsSame four three) same of
    (endpoints, external) =>
      (snapshotIntoExtensional (fst fixtureDictionaries) (replayedEnd (mixedSuffix four)) (replayedEnd (mixedSuffix three)) endpoints,
       SkipLeftInternal (oldDrop neighbors) (replayedTape (mixedSuffix four)) leftInternal
         (SkipRightInternal (newDrop neighbors) (replayedTape (mixedSuffix three)) rightInternal external))
