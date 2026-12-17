module DGamma.L2R82PassageCatalogPeer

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

||| Follow any observed early-tape catalog slot to the actual late tape.
||| A seed need not be the moved root. Earlier and later peers are exactly
||| the same rows; only the selected peer changes its birth ordinal.
export
0 passageCatalogPeer : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (passage : NativeRootPassage name key world error value old new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (slot : Nat) -> (item : RootCatalogEntry name key world error value) ->
  (0 read : head' (drop slot (scanRootCatalog 0 right)) = Just item) ->
  (mate : RootCatalogEntry name key world error value **
    (head' (drop slot (scanRootCatalog 0 left)) = Just mate,
     Either (item = mate)
       (item = MkRootCatalogEntry (transitionCount (passagePrefix passage)) (passageRoot passage) (passageComponent passage),
        mate = MkRootCatalogEntry (S (transitionCount (passagePrefix passage))) (passageRoot passage) (passageComponent passage))))
passageCatalogPeer ne ke passage base left right skip slot item read = case catalogSplicePeer (scanRootCatalog 0 base)
  (scanRootCatalog (S (S (transitionCount (passagePrefix passage)))) (passageOldTailTrail passage))
  (MkRootCatalogEntry (transitionCount (passagePrefix passage)) (passageRoot passage) (passageComponent passage))
  (MkRootCatalogEntry (S (transitionCount (passagePrefix passage))) (passageRoot passage) (passageComponent passage)) slot item
  (trans (sym (cong (\rows => head' (drop slot rows)) (passageNewCatalog ne ke passage base right skip))) read) of
  (mate ** (atPeer, shape)) => (mate **
    (trans (cong (\rows => head' (drop slot rows)) (passageOldCatalog ne ke passage base left skip)) atPeer, shape))
