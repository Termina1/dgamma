module DGamma.L2R87FactorizeFromRestoredAnchor

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R75CheckedReplay
import DGamma.L2R75CheckedMixedPacket
import DGamma.L2R75NativeRequests
import DGamma.L2R75MixedPacketRead
import DGamma.L2R75MixedPacketTape
import DGamma.L2R75MixedPacketTrail
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75BuildAnchoredMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R78RetainedFinish
import DGamma.L2R79RetainedBeginFinish
import DGamma.L2R83InteriorPhaseScan
import DGamma.L2R84FactorizeFromOperationalReads
import DGamma.L2R84OperationalPacketCertificates
import DGamma.L2R87ReadOperationalOne
import DGamma.L2R87ReadOperationalTwo
import DGamma.L2R87ReadOperationalThree
import DGamma.L2R87ReadOperationalFour
import DGamma.L2R87RemovePhaseScan

%default total
%unbound_implicits off

||| Admit and factorize the restricted tape from one restored scanner
||| check and the selected restored anchor. The same four native reads
||| produce the original check and populate both sides of each interior
||| cut in the factorization. Replay itself is not a scanner witness.
export
factorizeFromRestoredAnchor :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (anchor : Nat) ->
  (0 anchored : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual))
    (transitionCount (passagePrefix (reachedPassage actual))) = Just anchor) ->
  (0 checked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries)
    (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)) = True) ->
  (admitted : AnchoredPacketMacro actual ** PacketPrimitiveFactorization actual admitted)
factorizeFromRestoredAnchor actual anchor anchored checked = case readOperationalOne actual of
  (one ** oneRetained) => case readOperationalTwo actual of
    (two ** twoRetained) => build one two (readOperationalThree actual) (readOperationalFour actual) oneRetained twoRetained
  where
    build : (one : MixedPacketRead actual FZ) -> (two : MixedPacketRead actual (FS FZ)) ->
      (three : MixedPacketRead actual (FS (FS FZ))) -> (four : MixedPacketRead actual (FS (FS (FS FZ)))) ->
      (0 oneRetained : RetainedBeginFinish (mixedCoreRest one)) -> (0 twoRetained : RetainedFinish (mixedCoreRest two)) ->
      (admitted : AnchoredPacketMacro actual ** PacketPrimitiveFactorization actual admitted)
    build one two three four oneRetained twoRetained = finish (buildAnchoredMacro actual anchor anchored originalChecked checked)
      where
        operational : (slot : Fin 4) -> MixedPacketRead actual slot
        operational FZ = one
        operational (FS FZ) = two
        operational (FS (FS FZ)) = three
        operational (FS (FS (FS FZ))) = four

        0 originalChecked : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True
        originalChecked = removePhaseScan four (interiorPhaseScan {actual} operational oneRetained twoRetained checked (FS (FS (FS FZ))))

        finish : (admitted : AnchoredPacketMacro actual) -> (chosen : AnchoredPacketMacro actual ** PacketPrimitiveFactorization actual chosen)
        finish admitted = case factorizeFromOperationalReads {actual} admitted operational oneRetained twoRetained of
          Element factorization _ => (admitted ** factorization)
