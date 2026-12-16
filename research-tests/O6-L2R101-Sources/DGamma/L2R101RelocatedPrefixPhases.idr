module DGamma.L2R101RelocatedPrefixPhases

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
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R14PhaseSeed
import DGamma.L2R74QuietExtension
import DGamma.L2R82CatalogMemberRank
import DGamma.L2R82CatalogReadMember
import DGamma.L2R82CatalogSplicePeer
import DGamma.L2R82QuietPrefixPhaseGuard
import DGamma.L2R88PrefixAttainedPhases
import DGamma.L2R88PrefixInventoryAnchor
import DGamma.L2R88PrefixMaximumSeed
import DGamma.L2R88QuietInventoryAnchor
import DGamma.L2R101RelocatedAnchorAtRank

%default total
%unbound_implicits off

||| Follow any reached query to the same original rank. An attained release
||| maximum is physically in the prefix, so the accepted original event
||| supplies precisely the actual prefix phase guard, not a phase guess.
export
0 relocatedPrefixPhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, mid, oldEnd, newEnd : SystemState name key value world error} ->
  {past : Transitions first mid} -> {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (moving : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 oldQuiet : QuietExtension ne ke past old) -> (later : List (RootCatalogEntry name key world error value)) ->
  (0 oldSplit : scanRootCatalog 0 left = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past + 5) root moving :: later) ->
  (0 newSplit : scanRootCatalog 0 right = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past) root moving :: later) ->
  (0 accepted : phaseScanOk ne ke left = True) -> PrefixAttainedPhases ne ke base (scanRootCatalog 0 right)
relocatedPrefixPhases {name} {key} {world} {error} {value} {past} ne ke root moving base left right oldQuiet later oldSplit newSplit accepted =
  \slot, witnessed => atPrefix slot witnessed
  where
    0 atPrefix : PrefixAttainedPhases ne ke base (scanRootCatalog 0 right)
    atPrefix slot (query ** (member, attained)) = case catalogMemberRank (scanRootCatalog 0 right) query member of
      (rank ** atNew) => case catalogSplicePeer (scanRootCatalog 0 base) later
          (MkRootCatalogEntry (transitionCount past) root moving) (MkRootCatalogEntry (transitionCount past + 5) root moving)
          rank query (trans (sym (cong (\rows => head' (drop rank rows)) newSplit)) atNew) of
        (peer ** (atOld, _)) => through rank peer atNew (trans (cong (\rows => head' (drop rank rows)) oldSplit) atOld)
      where
        0 early : LT slot (transitionCount past)
        early = fst (snd (prefixMaximumSeed ne ke base (scanRootCatalog 0 right) (catalogOrdinal query) (S slot) attained))

        0 through : (rank : Nat) -> (peer : RootCatalogEntry name key world error value) ->
          (0 readNew : head' (drop rank (scanRootCatalog 0 right)) = Just query) ->
          (0 readOld : head' (drop rank (scanRootCatalog 0 left)) = Just peer) ->
          maybe False (\event => maybe False (\actor => phaseReleaseCheck ne actor 0 slot False (phaseEvents ne base)) (fst event))
            (head' (drop slot (phaseEvents ne base))) = True
        through rank peer readNew readOld = case phaseSeedAtAnchor ne ke left peer (S slot)
            (trans (quietInventoryAnchor oldQuiet base left (catalogOrdinal peer))
              (trans (sym (relocatedAnchorAtRank ne ke root moving base left right later oldSplit newSplit rank peer query readOld readNew)) attained))
            (catalogReadMember (scanRootCatalog 0 left) rank peer readOld) accepted of
          MkAnyHit seed _ checked => trans (sym (quietPrefixPhaseGuard oldQuiet base left slot early))
            (snd (snd (snd (phaseSeedAcceptedParts ne ke left peer seed (S slot) checked))))
