module DGamma.L2R81AdmittedYieldPhaseAgreement

import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R73AcceptedAnchorSeed
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75NativeRequests
import DGamma.L2R75CheckedReplay
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R81YieldSeedPhaseAgreement
import DGamma.L2R81AdmittedYieldSeed

%default total
%unbound_implicits off

||| Use the admitted macro to supply the restored seed, not a caller's
||| separate phase, release or source observation. The transfer is only
||| the release-ordinal phase check, never whole-catalog acceptance.
export
0 admittedYieldPhaseAgreement :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) -> (completed : FirstFourPacketLegs actual) ->
  (actor : Nat ** (LT (pred (anchorCut (admittedYieldSeed admitted))) (transitionCount (passagePrefix (reachedPassage actual))),
    phaseReleaseCheck (fst fixtureDictionaries) actor 0 (pred (anchorCut (admittedYieldSeed admitted))) False
      (phaseEvents (fst fixtureDictionaries) (mixedPacketTrail (reachedOne completed))) = True))
admittedYieldPhaseAgreement admitted completed = yieldSeedPhaseAgreement (reachedOne completed) (exactBeginReplay completed)
  (admittedYieldSeed admitted)
