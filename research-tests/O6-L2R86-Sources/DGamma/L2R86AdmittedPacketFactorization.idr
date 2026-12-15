module DGamma.L2R86AdmittedPacketFactorization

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
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75TapePhaseEvidence
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R75PacketPrimitiveFactorizationObligation
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R84FactorizeFromOperationalReads
import DGamma.L2R84OperationalPacketCertificates
import DGamma.L2R85ProduceOperationalFour
import DGamma.L2R86ProduceOperationalThree
import DGamma.L2R86ProduceOperationalTwo
import DGamma.L2R86ProduceOperationalOne

%default total
%unbound_implicits off

||| Inhabit the original R75 *admitted-domain* obligation. All four
||| middle reads are produced and shared literally with R84's five legs.
||| No additional premise on those reads, replay, placement or ranks.
export
admittedPacketFactorization : PacketPrimitiveFactorizationObligation
admittedPacketFactorization actual admitted = case produceOperationalOne actual admitted of
  (one ** oneRetained) => case produceOperationalTwo actual admitted of
    (two ** twoRetained) => build one two (produceOperationalThree actual admitted)
      (produceOperationalFour actual admitted) oneRetained twoRetained
  where
    build : (one : MixedPacketRead actual FZ) -> (two : MixedPacketRead actual (FS FZ)) ->
      (three : MixedPacketRead actual (FS (FS FZ))) -> (four : MixedPacketRead actual (FS (FS (FS FZ)))) ->
      (0 oneRetained : RetainedBeginFinish (mixedCoreRest one)) -> (0 twoRetained : RetainedFinish (mixedCoreRest two)) ->
      PacketPrimitiveFactorization actual admitted
    build one two three four oneRetained twoRetained =
      case factorizeFromOperationalReads {actual} admitted operational oneRetained twoRetained of
        Element factorization _ => factorization
      where
        operational : (slot : Fin 4) -> MixedPacketRead actual slot
        operational FZ = one
        operational (FS FZ) = two
        operational (FS (FS FZ)) = three
        operational (FS (FS (FS FZ))) = four
