module DGamma.L2R83PairedQuerySeed

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R7ObservedAny
import DGamma.L2R10PhaseScan
import DGamma.L2R12PhaseAccepted
import DGamma.L2R18NativePassage
import DGamma.L2R74QuietExtension
import DGamma.L2R82CatalogMemberRank
import DGamma.L2R82CatalogReadMember
import DGamma.L2R82PassageCatalogPeer
import DGamma.L2R82PhaseSeedCheckPeer

%default total
%unbound_implicits off

||| Decode the early scanner's existential seed at a paired query, then
||| follow that seed's own rank forward to the real late catalog.
export
0 pairedQuerySeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (oldQuiet : QuietExtension ne ke (passagePrefix passage) old) ->
  (newQuiet : QuietExtension ne ke (passagePrefix passage) new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (rank, anchor : Nat) -> (early, late : RootCatalogEntry name key world error value) ->
  (0 atEarly : head' (drop rank (scanRootCatalog 0 right)) = Just early) ->
  (0 atLate : head' (drop rank (scanRootCatalog 0 left)) = Just late) ->
  (0 anchored : anchorOf ne ke right (catalogOrdinal early) = Just anchor) ->
  (0 checked : phaseScanOk ne ke right = True) ->
  AnyHit (phaseAnchorSeedCheck ne ke left late anchor) (scanRootCatalog 0 left)
pairedQuerySeed {ne} {ke} passage oldQuiet newQuiet base left right skip rank anchor early late atEarly atLate anchored checked =
  case phaseSeedAtAnchor ne ke right early anchor anchored (catalogReadMember (scanRootCatalog 0 right) rank early atEarly) checked of
    MkAnyHit seed member accepted => case catalogMemberRank (scanRootCatalog 0 right) seed member of
      (slot ** atSeed) => case passageCatalogPeer ne ke passage base left right skip slot seed atSeed of
        (mate ** (atMate, shape)) => MkAnyHit mate (catalogReadMember (scanRootCatalog 0 left) slot mate atMate)
          (phaseSeedCheckPeer oldQuiet newQuiet base left right (passageRoot passage) (passageComponent passage)
            rank slot anchor early late seed mate atEarly atLate atSeed atMate shape accepted)
