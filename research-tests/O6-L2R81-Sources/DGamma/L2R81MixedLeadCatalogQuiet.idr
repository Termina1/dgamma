module DGamma.L2R81MixedLeadCatalogQuiet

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
import DGamma.L2R20RetireScans
import DGamma.L2R26WordBirth
import DGamma.L2R32PrefixCausality
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut

%default total
%unbound_implicits off

||| Any authentic retained subprefix of the old packet has no root birth.
||| Derive it from that packet's empty scan through the actual cut split.
export
0 mixedLeadCatalogQuiet :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> {slot : Fin 4} -> (cut : MixedPacketCut actual slot) ->
  (offset : Nat) -> scanRootCatalog offset (nativeTrailOfChain (segmentLeft cut)) = []
mixedLeadCatalogQuiet actual cut offset = emptyLead (scanRootCatalog offset (nativeTrailOfChain (segmentLeft cut)))
  (scanRootCatalog (transitionCount (segmentLeft cut) + offset) (nativeTrailOfChain (segmentRight cut)))
  (trans (sym (fst (retireNativeScanAppend (fst fixtureDictionaries) (snd fixtureDictionaries)
    (passageComponent (reachedPassage actual)) offset 0
    (nativeTrailOfChain (segmentLeft cut)) (nativeTrailOfChain (segmentRight cut)))))
    (trans (cong (scanRootCatalog offset) (nativeResearchTapeExact
       (appendAvailability (nativeTrailOfChain (segmentLeft cut)) (nativeTrailOfChain (segmentRight cut)))))
      (trans (cong (\whole => scanRootCatalog offset (nativeTrailOfChain whole)) (segmentExact cut))
        (trans (cong (scanRootCatalog offset) (sym (nativeResearchTapeExact
          (assembledTrail (assembleCoreNative (oldFamily actual) (passageOldPacket (reachedPassage actual))))))) originalQuiet))))
  where
    0 emptyLead : (lead, rest : List (RootCatalogEntry Nat Bool Unit String (\_ => Unit))) ->
      (0 empty : lead ++ rest = []) -> lead = []
    emptyLead [] rest empty = Refl
    emptyLead (_ :: _) rest Refl impossible

    0 originalQuiet : scanRootCatalog offset
      (assembledTrail (assembleCoreNative (oldFamily actual) (passageOldPacket (reachedPassage actual)))) = []
    originalQuiet = Refl
