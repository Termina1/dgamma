module DGamma.L2R80AssembleYieldFactorization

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
import DGamma.L2R5RootCatalog
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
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
import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R77FirstTwoPacketLegs
import DGamma.L2R77RankedNativeLex
import DGamma.L2R78FirstThreePacketLegs
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R80FifthPrimitiveYieldLeg
import DGamma.L2R80YieldIntermediates

%default total
%unbound_implicits off

||| Supply all five fields of the factorization on the supplied admitted
||| macro. The first four proofs and tapes are reused literally. The fifth
||| consumes an explicit positive rank certificate, not a universal guard.
export
assembleYieldFactorization :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (completed : FirstFourPacketLegs actual) ->
  (0 ranked : RankedNativeLex (fst fixtureDictionaries) (snd fixtureDictionaries) (mixedPacketTrail (reachedOne completed))
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) root
    (length (scanRootCatalog 0 (passagePrefixTrail (reachedPassage actual))))) ->
  PacketPrimitiveFactorization actual admitted
assembleYieldFactorization admitted completed ranked = MkPacketPrimitiveFactorization (yieldIntermediates completed)
  (firstRemove (firstTwoLegs (firstThreeLegs completed))) (secondRetire (firstTwoLegs (firstThreeLegs completed)))
  (thirdFinish (firstThreeLegs completed)) (fourthBegin completed)
  (fifthPrimitiveYieldLeg (reachedOne completed) (exactBeginReplay completed) ranked)
