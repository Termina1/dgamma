module DGamma.L2R83PassageEarlierPeer

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R18NativePassage
import DGamma.L2R82PassageOldCatalog
import DGamma.L2R82PassageNewCatalog
import DGamma.L2R82CatalogSplicePeer

%default total
%unbound_implicits off

||| Follow a real late query rank back to the early catalog. The two selected
||| rows are interchanged in the splice proof, not in the operational passage.
export
0 passageEarlierPeer : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (passage : NativeRootPassage name key world error value old new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (rank : Nat) -> (late : RootCatalogEntry name key world error value) ->
  (0 read : head' (drop rank (scanRootCatalog 0 left)) = Just late) ->
  (early : RootCatalogEntry name key world error value **
    head' (drop rank (scanRootCatalog 0 right)) = Just early)
passageEarlierPeer ne ke passage base left right skip rank late read = case catalogSplicePeer (scanRootCatalog 0 base)
  (scanRootCatalog (S (S (transitionCount (passagePrefix passage)))) (passageOldTailTrail passage))
  (MkRootCatalogEntry (S (transitionCount (passagePrefix passage))) (passageRoot passage) (passageComponent passage))
  (MkRootCatalogEntry (transitionCount (passagePrefix passage)) (passageRoot passage) (passageComponent passage)) rank late
  (trans (sym (cong (\rows => head' (drop rank rows)) (passageOldCatalog ne ke passage base left skip))) read) of
  (early ** (atEarly, _)) => (early **
    trans (cong (\rows => head' (drop rank rows)) (passageNewCatalog ne ke passage base right skip)) atEarly)
