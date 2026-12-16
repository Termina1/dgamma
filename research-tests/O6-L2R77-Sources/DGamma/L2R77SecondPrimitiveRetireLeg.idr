module DGamma.L2R77SecondPrimitiveRetireLeg

import Data.DPair
import Data.Fin
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76NativeResidual
import DGamma.L2R76NativeResidualAppend
import DGamma.L2R76NativePacketRemove
import DGamma.L2R77NativePacketRetire

import DGamma.Coeffects
import DGamma.Effects
import DGamma.L2R2SmallStates
import DGamma.L2R76FourCutRemove
import DGamma.L2R77ThreeCutResidual
import DGamma.L2R77BridgeResiduals

import DGamma.L2R75NativeRequests
import DGamma.L2R77OldRetireBridge
import DGamma.L2R77ThreeCutRequests
import DGamma.L2R77ReadNativeRequestHead

import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R76NativeRequestCount
import DGamma.L2R77NativeWidthTwo

import DGamma.L2R75MixedPacketTape
import DGamma.L2R76RemovePairPrefix
import DGamma.L2R76MixedRemovePairSplit
import DGamma.L2R77RetirePairPrefix
import DGamma.L2R77MixedRootEdge
import DGamma.L2R77RetirePrefixLink

import DGamma.L2R76MixedRemoveRead
import DGamma.L2R77MixedThreeRead
import DGamma.L2R77OldRetireRead
import DGamma.L2R77RetireOldSplit
import DGamma.L2R77RetireNewSplit
import DGamma.L2R77RetireNeighbors

import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R26WordBirth
import DGamma.L2R76NativeWordFromRequests
import DGamma.L2R77MixedSuffixRequestsSame
import DGamma.L2R77NativeChainHeadWord

import DGamma.L2R18NativePassage
import DGamma.L2R77RetireContinuationWord

import DGamma.Coeffects
import DGamma.Effects
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R77CatalogOldCross
import DGamma.L2R77PrefixCatalogExact
import DGamma.L2R77RetirePrefixTrail
import DGamma.L2R77RetireRootSlots
import DGamma.L2R77SecondRetireGeometry

import Data.Vect
import DGamma.L2R5Extensional
import DGamma.L2R6Anchors
import DGamma.L2R18PhaseLexMove
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R77RankedNativeLex
import DGamma.L2R77RetirePrefixCount
import DGamma.L2R77SecondRetireContinuations
import DGamma.L2R77SecondRetireExternal

%default total
%unbound_implicits off

||| Assemble the second R75 primitive leg conditional on strict descent
||| at the actual birth rank. Every geometric and endpoint field comes
||| from the genuine k=4 and k=3 tapes; phases remain separately checked.
export
0 secondPrimitiveRetireLeg : {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {four : MixedPacketRead actual (FS (FS (FS FZ)))} -> {three : MixedPacketRead actual (FS (FS FZ))} ->
  (neighbors : RetireNeighbors four three) ->
  (0 ranked : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail four) (mixedPacketTrail three) root
    (length (scanRootCatalog 0 (retirePrefixTrail actual (mixedCut three))))) ->
  PrimitivePacketLeg (mixedPacketTrail four) (mixedPacketTrail three) root comp (ORetire 5)
    (transitionCount (passagePrefix (reachedPassage actual)) + 3)
secondPrimitiveRetireLeg {actual} {three} neighbors ranked =
  MkPrimitivePacketLeg (secondRetireGeometry neighbors) (movedRootExact actual) (movedComponentExact actual) Refl
    (retirePrefixCount actual (mixedCut three)) (secondRetireExternal neighbors) (fst (secondRetireContinuations neighbors)) (nativeLex ranked)
