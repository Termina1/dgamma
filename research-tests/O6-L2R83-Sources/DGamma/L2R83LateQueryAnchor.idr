module DGamma.L2R83LateQueryAnchor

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
import DGamma.L2R18NativePassage
import DGamma.L2R74QuietExtension
import DGamma.L2R82CatalogMemberRank
import DGamma.L2R82PassageAnchorAtRank
import DGamma.L2R83PassageEarlierPeer

%default total
%unbound_implicits off

||| Every actual late catalog member has a query peer at the same rank,
||| with equal inherited release anchor, including the Nothing case.
export
0 lateQueryAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  (late : RootCatalogEntry name key world error value) -> (0 member : Elem late (scanRootCatalog 0 left)) ->
  (rank : Nat ** (early : RootCatalogEntry name key world error value **
    (head' (drop rank (scanRootCatalog 0 right)) = Just early,
     head' (drop rank (scanRootCatalog 0 left)) = Just late,
     anchorOf ne ke right (catalogOrdinal early) = anchorOf ne ke left (catalogOrdinal late))))
lateQueryAnchor {ne} {ke} passage oldQuiet newQuiet base left right skip late member =
  case catalogMemberRank (scanRootCatalog 0 left) late member of
    (rank ** atLate) => case passageEarlierPeer ne ke passage base left right skip rank late atLate of
      (early ** atEarly) => (rank ** (early ** (atEarly, atLate,
        snd (passageAnchorAtRank passage oldQuiet newQuiet base left right skip rank early late atEarly atLate))))
