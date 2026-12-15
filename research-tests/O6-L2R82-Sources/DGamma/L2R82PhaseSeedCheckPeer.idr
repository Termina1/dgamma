module DGamma.L2R82PhaseSeedCheckPeer

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R14PhaseRelease
import DGamma.L2R14PhaseSeed
import DGamma.L2R23GroupRanks
import DGamma.L2R74QuietExtension
import DGamma.L2R74QuietOmegaConfinement
import DGamma.L2R82CatalogReadMember
import DGamma.L2R82CatalogEligibilityByRank
import DGamma.L2R82KeyForcedAtMember
import DGamma.L2R82PeerSeedReleaseLists
import DGamma.L2R82PeerFilteredOmega
import DGamma.L2R82QuietPrefixPhaseGuard

%default total
%unbound_implicits off

||| Transfer the four actual seed tests from early to late at paired
||| physical ranks and the same release cut. This is a local acceptance
||| predicate, not a phaseScanOk or operational replay proof.
export
0 phaseSeedCheckPeer : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, pivot, oldEnd, newEnd : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (oldQuiet : QuietExtension ne ke past old) -> (newQuiet : QuietExtension ne ke past new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (root : name) -> (comp : Component key value world error) ->
  (queryRank, seedRank, anchor : Nat) -> (query, peer, seed, mate : RootCatalogEntry name key world error value) ->
  (0 readQuery : head' (drop queryRank (scanRootCatalog 0 right)) = Just query) ->
  (0 readPeer : head' (drop queryRank (scanRootCatalog 0 left)) = Just peer) ->
  (0 readSeed : head' (drop seedRank (scanRootCatalog 0 right)) = Just seed) ->
  (0 readMate : head' (drop seedRank (scanRootCatalog 0 left)) = Just mate) ->
  (0 shape : Either (seed = mate)
    (seed = MkRootCatalogEntry (transitionCount past) root comp, mate = MkRootCatalogEntry (S (transitionCount past)) root comp)) ->
  (0 accepted : phaseAnchorSeedCheck ne ke right query anchor seed = True) ->
  phaseAnchorSeedCheck ne ke left peer anchor mate = True
phaseSeedCheckPeer {ne} {ke} {past} oldQuiet newQuiet base left right root comp queryRank seedRank anchor
    query peer seed mate readQuery readPeer readSeed readMate shape accepted =
  trans (sym (cong2 both eligible (cong2 both keyed (cong2 both (cong (elemDec @{the (DecEq Nat) %search} slot) filtered) phase)))) accepted
  where
    both : Bool -> Bool -> Bool
    both a b = a && b

    0 slot : Nat
    slot = pred anchor

    0 eligible : (catalogOrdinal seed <= catalogOrdinal query) = (catalogOrdinal mate <= catalogOrdinal peer)
    eligible = trans (catalogEligibilityByRank (nativeSlotOrder 0 right) seedRank queryRank seed query readSeed readQuery)
      (sym (catalogEligibilityByRank (nativeSlotOrder 0 left) seedRank queryRank mate peer readMate readPeer))

    0 keyed : keyForcedOrdinal ne ke right (catalogOrdinal seed) = keyForcedOrdinal ne ke left (catalogOrdinal mate)
    keyed = trans (keyForcedAtMember ne ke right seed (catalogReadMember (scanRootCatalog 0 right) seedRank seed readSeed))
      (trans (cong (not . null) (fst (peerSeedReleaseLists oldQuiet newQuiet base left right root comp seed mate shape)))
        (sym (keyForcedAtMember ne ke left mate (catalogReadMember (scanRootCatalog 0 left) seedRank mate readMate))))

    0 hits : List Nat
    hits = releaseOrdinalScan ne ke (catalogComponent seed) right

    0 filtered : filter (\at => at < catalogOrdinal seed) hits =
      filter (\at => at < catalogOrdinal mate) (releaseOrdinalScan ne ke (catalogComponent mate) left)
    filtered = peerFilteredOmega oldQuiet newQuiet base left right root comp seed mate shape

    0 early : LT slot (transitionCount past)
    early = quietOmegaConfinement newQuiet right (catalogComponent seed) slot
      (phaseFilterMember (\at => at < catalogOrdinal seed) slot hits
        (phaseMemberAtDecision (the (DecEq Nat) %search) slot (filter (\at => at < catalogOrdinal seed) hits)
          (isElem @{the (DecEq Nat) %search} slot (filter (\at => at < catalogOrdinal seed) hits)) Refl
          (fst (snd (snd (phaseSeedAcceptedParts ne ke right query seed anchor accepted))))))

    0 phase : maybe False (\event => maybe False (\actor => phaseReleaseCheck ne actor 0 slot False (phaseEvents ne right)) (fst event))
      (head' (drop slot (phaseEvents ne right))) =
      maybe False (\event => maybe False (\actor => phaseReleaseCheck ne actor 0 slot False (phaseEvents ne left)) (fst event))
        (head' (drop slot (phaseEvents ne left)))
    phase = trans (quietPrefixPhaseGuard newQuiet base right slot early) (sym (quietPrefixPhaseGuard oldQuiet base left slot early))
