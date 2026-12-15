module DGamma.L2R80FifthPrimitiveYieldLeg

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R18NativePassage
import DGamma.L2R26WordBirth
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R77MixedRootEdge
import DGamma.L2R77RankedNativeLex
import DGamma.L2R79OneCutChildInsert
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80RestoredYieldTail
import DGamma.L2R80YieldContinuations
import DGamma.L2R80FifthYieldGeometry
import DGamma.L2R80FifthYieldExternal

%default total
%unbound_implicits off

||| Produce the fifth genuine primitive leg if the exact k=1→0 ranked
||| check succeeds. Read the crossed Child edge from the reached cut;
||| both the restored endpoint and all its suffix edges are literal.
export
0 fifthPrimitiveYieldLeg :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (one : MixedPacketRead actual FZ) ->
  (recorded : RetainedBeginFinish (mixedCoreRest one)) ->
  (0 ranked : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail one)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root
    (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))) ->
  PrimitivePacketLeg (mixedPacketTrail one)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root comp
    (OInsert 5 (ChildOf 2) (smallComponent False)) (transitionCount (passagePrefix (reachedPassage actual)))
fifthPrimitiveYieldLeg {actual} one recorded ranked = case oneCutChildInsert actual (mixedCut one) of
  (child ** (exact, label, _)) => MkPrimitivePacketLeg (fifthYieldGeometry one recorded child exact label)
    (movedRootExact actual) (movedComponentExact actual) Refl Refl (fifthYieldExternal one recorded child exact label)
    (snapshotIntoExtensional (fst fixtureDictionaries) (replayedEnd (mixedSuffix one)) newEnd (fst (yieldContinuations one recorded)))
    (nativeLex ranked)
