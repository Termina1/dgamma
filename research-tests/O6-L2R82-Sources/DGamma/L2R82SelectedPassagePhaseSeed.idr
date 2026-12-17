module DGamma.L2R82SelectedPassagePhaseSeed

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
import DGamma.L2R12PhaseAccepted
import DGamma.L2R18NativePassage
import DGamma.L2R74QuietExtension
import DGamma.L2R82CatalogMemberRank
import DGamma.L2R82PassageCatalogPeer
import DGamma.L2R82PassageAnchorAtRank
import DGamma.L2R82PassageSelectedRank
import DGamma.L2R82PhaseSeedCheckPeer

%default total
%unbound_implicits off

||| Transfer a seed of the actual selected early birth to the selected late
||| birth. Preserve its anchor and follow the seed's own physical rank;
||| the seed itself need not be the selected root. No whole scan assumed
||| on the late tape and none returned.
export
0 selectedPassagePhaseSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (passage : NativeRootPassage name key world error value old new) ->
  (oldQuiet : QuietExtension ne ke (passagePrefix passage) old) -> (newQuiet : QuietExtension ne ke (passagePrefix passage) new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (anchor : Nat) -> (seed : RootCatalogEntry name key world error value) ->
  (0 anchored : anchorOf ne ke right (transitionCount (passagePrefix passage)) = Just anchor) ->
  (0 chosen : Elem seed (scanRootCatalog 0 right)) ->
  (0 accepted : phaseAnchorSeedCheck ne ke right
    (MkRootCatalogEntry (transitionCount (passagePrefix passage)) (passageRoot passage) (passageComponent passage)) anchor seed = True) ->
  (mate : RootCatalogEntry name key world error value ** (slot : Nat **
    (head' (drop slot (scanRootCatalog 0 right)) = Just seed,
     head' (drop slot (scanRootCatalog 0 left)) = Just mate,
     anchorOf ne ke left (S (transitionCount (passagePrefix passage))) = Just anchor,
     phaseAnchorSeedCheck ne ke left
       (MkRootCatalogEntry (S (transitionCount (passagePrefix passage))) (passageRoot passage) (passageComponent passage)) anchor mate = True)))
selectedPassagePhaseSeed {ne} {ke} passage oldQuiet newQuiet base left right skip anchor seed anchored chosen accepted =
  case catalogMemberRank (scanRootCatalog 0 right) seed chosen of
    (slot ** readSeed) => case passageCatalogPeer ne ke passage base left right skip slot seed readSeed of
      (mate ** (readMate, shape)) => case passageSelectedRank ne ke passage base left right skip of
        (readPeer, readQuery) => (mate ** (slot ** (readSeed, readMate, sameAnchor readQuery readPeer,
          phaseSeedCheckPeer oldQuiet newQuiet base left right (passageRoot passage) (passageComponent passage)
            (length (scanRootCatalog 0 base)) slot anchor
            (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage))
            (MkRootCatalogEntry (S cut) (passageRoot passage) (passageComponent passage)) seed mate
            readQuery readPeer readSeed readMate shape accepted)))
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 sameAnchor :
      (0 atEarly : head' (drop (length (scanRootCatalog 0 base)) (scanRootCatalog 0 right)) =
        Just (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage))) ->
      (0 atLate : head' (drop (length (scanRootCatalog 0 base)) (scanRootCatalog 0 left)) =
        Just (MkRootCatalogEntry (S cut) (passageRoot passage) (passageComponent passage))) ->
      anchorOf ne ke left (S cut) = Just anchor
    sameAnchor atEarly atLate = trans (sym (snd (passageAnchorAtRank passage oldQuiet newQuiet base left right skip
      (length (scanRootCatalog 0 base)) (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage))
      (MkRootCatalogEntry (S cut) (passageRoot passage) (passageComponent passage)) atEarly atLate))) anchored
