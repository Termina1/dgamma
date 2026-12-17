module DGamma.L2R82PassageSelectedRank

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

%default total
%unbound_implicits off

||| Read both actual catalog rows at the length of the common prefix.
||| The selected occurrence is identified even with repeated root names.
export
0 passageSelectedRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (passage : NativeRootPassage name key world error value old new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 skip : (root : name) -> (comp : Component key value world error) -> Not (passageCrossed passage = OInsert root Root comp)) ->
  (head' (drop (length (scanRootCatalog 0 base)) (scanRootCatalog 0 left)) =
    Just (MkRootCatalogEntry (S (transitionCount (passagePrefix passage))) (passageRoot passage) (passageComponent passage)),
   head' (drop (length (scanRootCatalog 0 base)) (scanRootCatalog 0 right)) =
    Just (MkRootCatalogEntry (transitionCount (passagePrefix passage)) (passageRoot passage) (passageComponent passage)))
passageSelectedRank {name} {key} {world} {error} {value} ne ke passage base left right skip =
  (trans (cong (\rows => head' (drop (length prior) rows)) (passageOldCatalog ne ke passage base left skip))
    (joined prior (MkRootCatalogEntry (S cut) (passageRoot passage) (passageComponent passage))),
   trans (cong (\rows => head' (drop (length prior) rows)) (passageNewCatalog ne ke passage base right skip))
    (joined prior (MkRootCatalogEntry cut (passageRoot passage) (passageComponent passage))))
  where
    0 cut : Nat
    cut = transitionCount (passagePrefix passage)

    0 prior : List (RootCatalogEntry name key world error value)
    prior = scanRootCatalog 0 base

    0 later : List (RootCatalogEntry name key world error value)
    later = scanRootCatalog (S (S cut)) (passageOldTailTrail passage)

    0 joined : (before : List (RootCatalogEntry name key world error value)) ->
      (selected : RootCatalogEntry name key world error value) ->
      head' (drop (length before) (before ++ selected :: later)) = Just selected
    joined [] selected = Refl
    joined (_ :: rest) selected = joined rest selected
