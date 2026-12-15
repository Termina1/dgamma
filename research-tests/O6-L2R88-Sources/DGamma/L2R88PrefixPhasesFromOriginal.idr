module DGamma.L2R88PrefixPhasesFromOriginal

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R7ObservedAny
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R12PacketContiguity
import DGamma.L2R14PhaseSeed
import DGamma.L2R72RestoredPassage
import DGamma.L2R72RestoredPacketTape
import DGamma.L2R72RestoredPacketTrail
import DGamma.L2R74OldQuietExtension
import DGamma.L2R75OriginalMacroTrail
import DGamma.L2R82QuietPrefixPhaseGuard
import DGamma.L2R88PrefixInventoryAnchor
import DGamma.L2R88QuietInventoryAnchor
import DGamma.L2R88PrefixMaximumSeed
import DGamma.L2R88PrefixAttainedPhases
import DGamma.L2R88PacketPrefixAnchorPeer

%default total
%unbound_implicits off

||| Produce exactly the restored inventory's attained-prefix criterion
||| from genuine original scanner acceptance. Follow the query, not the
||| original seed: its acceptance supplies only the event conjunct at the
||| same maximum. The restored seed and cap are reconstructed separately.
export
0 prefixPhasesFromOriginal :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (0 accepted : phaseScanOk (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual) = True) ->
  PrefixAttainedPhases (fst fixtureDictionaries) (snd fixtureDictionaries) (passagePrefixTrail (reachedPassage actual))
    (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)))
prefixPhasesFromOriginal actual accepted slot (query ** (member, attained)) =
  case packetPrefixAnchorPeer actual query member of
    (peer ** (oldMember, sameAnchor)) =>
      trans (sym (quietPrefixPhaseGuard (oldQuietExtension actual) (passagePrefixTrail (reachedPassage actual))
          (originalMacroTrail actual) slot early))
        (oldGuard peer oldMember (trans
          (quietInventoryAnchor (oldQuietExtension actual) (passagePrefixTrail (reachedPassage actual))
            (originalMacroTrail actual) (catalogOrdinal peer))
          (trans (sym sameAnchor) attained)))
  where
    0 early : LT slot (transitionCount (passagePrefix (reachedPassage actual)))
    early = fst (snd (prefixMaximumSeed (fst fixtureDictionaries) (snd fixtureDictionaries)
      (passagePrefixTrail (reachedPassage actual))
      (scanRootCatalog 0 (restoredPacketTrail (oldFamily actual) (newFamily actual) (reachedPassage actual)))
      (catalogOrdinal query) (S slot) attained))

    0 oldGuard : (peer : RootCatalogEntry Nat Bool Unit String (\_ => Unit)) ->
      (0 born : Elem peer (scanRootCatalog 0 (originalMacroTrail actual))) ->
      (0 anchored : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) (originalMacroTrail actual)
        (catalogOrdinal peer) = Just (S slot)) ->
      maybe False (\event => maybe False (\actor => phaseReleaseCheck (fst fixtureDictionaries) actor 0 slot False
        (phaseEvents (fst fixtureDictionaries) (originalMacroTrail actual))) (fst event))
        (head' (drop slot (phaseEvents (fst fixtureDictionaries) (originalMacroTrail actual)))) = True
    oldGuard peer born anchored = case phaseSeedAtAnchor (fst fixtureDictionaries) (snd fixtureDictionaries)
        (originalMacroTrail actual) peer (S slot) anchored born accepted of
      MkAnyHit seed _ checked => snd (snd (snd (phaseSeedAcceptedParts (fst fixtureDictionaries) (snd fixtureDictionaries)
        (originalMacroTrail actual) peer seed (S slot) checked)))
