module DGamma.L2R78ThirdPrimitiveFinishLeg

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R23GroupRanks
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedRootOccurrence
import DGamma.L2R78FinishPairPrefix
import DGamma.L2R78FinishPrefixTrail
import DGamma.L2R5Extensional
import DGamma.L2R18NativePassage
import DGamma.L2R74NativeCatalogLex
import DGamma.L2R75PrimitivePacketLeg
import DGamma.L2R77RankedNativeLex
import DGamma.L2R78RetainedFinish
import DGamma.L2R78FinishNeighbors
import DGamma.L2R78FinishPrefixCount
import DGamma.L2R78ThirdFinishGeometry
import DGamma.L2R78ThirdFinishExternal
import DGamma.L2R78ThirdFinishContinuations

%default total
%unbound_implicits off

||| The strict ranked guard is independent of the two actual native
||| Finishes and their continuations. Reuse those exact tapes in R75.
export
0 thirdPrimitiveFinishLeg :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} ->
  {three : MixedPacketRead actual (FS (FS FZ))} -> {two : MixedPacketRead actual (FS FZ)} ->
  (neighbors : FinishNeighbors three two) -> RetainedFinish (mixedCoreRest two) ->
  (0 ranked : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail three) (mixedPacketTrail two) root
    (length (scanRootCatalog 0 (finishPrefixTrail actual (mixedCut two))))) ->
  PrimitivePacketLeg (mixedPacketTrail three) (mixedPacketTrail two) root comp (LAdvance 2)
    (transitionCount (passagePrefix (reachedPassage actual)) + 2)
thirdPrimitiveFinishLeg {actual} {two} neighbors retained ranked =
  MkPrimitivePacketLeg (thirdFinishGeometry neighbors) (movedRootExact actual) (movedComponentExact actual) Refl
    (finishPrefixCount actual (mixedCut two)) (thirdFinishExternal neighbors retained)
    (fst (thirdFinishContinuations neighbors retained)) (nativeLex ranked)
