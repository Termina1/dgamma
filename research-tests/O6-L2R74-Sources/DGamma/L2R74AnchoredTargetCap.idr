module DGamma.L2R74AnchoredTargetCap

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
import DGamma.L2R13ForcedAnchor
import DGamma.L2R14PhaseRelease
import DGamma.L2R23GroupRanks
import DGamma.L2R23SelectedMaximum
import DGamma.L2R31CausalAnchor
import DGamma.L2R31TerminalMeasure
import DGamma.L2R74FilteredSlotOrder
import DGamma.L2R74SlotLengthCap
import DGamma.L2R74TargetRows

%default total
%unbound_implicits off

||| An anchored full target is at most the common-prefix cut. Same-anchor
||| roots occupy distinct slots at/after the anchor, and the different-
||| anchor contribution is at most the exclusive end of the prefix.
export
0 anchoredTargetCap : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {first, pivot : SystemState name key value world error} -> {past : Transitions first pivot} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (anchor : Nat) -> (0 room : LTE anchor (transitionCount past)) ->
  LTE (targetRows (anchorOf ne ke base) (Just anchor) (scanRootCatalog 0 base)) (transitionCount past)
anchoredTargetCap {name} {key} {world} {error} {value} ne ke {past} base anchor room =
  capMax (anchor + length (filter same rows)) (fromMaybe 0 (lastReleaseCut (map catalogOrdinal (filter (not . same) rows))))
    (slotLengthCap (filteredSlotOrder same (nativeSlotOrder 0 base) anchor lower) (transitionCount past) room (each same))
    (prefixOrdinalMaximum (transitionCount past) (filter (not . same) rows) (each (not . same)))
  where
    0 rows : List (RootCatalogEntry name key world error value)
    rows = scanRootCatalog 0 base

    same : RootCatalogEntry name key world error value -> Bool
    same e = (==) @{the (Eq (Maybe Nat)) %search} (anchorOf ne ke base (catalogOrdinal e)) (Just anchor)

    0 each : (test : RootCatalogEntry name key world error value -> Bool) ->
      (e : RootCatalogEntry name key world error value) -> (0 present : Elem e (filter test rows)) -> LT (catalogOrdinal e) (transitionCount past)
    each test e present = catalogBirthBeforeEnd base e (phaseFilterMember test e rows present)

    0 lower : (e : RootCatalogEntry name key world error value) -> (0 present : Elem e rows) ->
      (0 accepted : same e = True) -> LTE anchor (catalogOrdinal e)
    lower e present accepted = readAnchor (anchorOf ne ke base (catalogOrdinal e)) Refl
      where
        0 readAnchor : (seen : Maybe Nat) -> (0 exact : anchorOf ne ke base (catalogOrdinal e) = seen) -> LTE anchor (catalogOrdinal e)
        readAnchor Nothing exact = void (absurd (trans (sym (cong (\seen => (==) @{the (Eq (Maybe Nat)) %search} seen (Just anchor)) exact)) accepted))
        readAnchor (Just current) exact = anchorDoesNotSeeFuture ne ke base (catalogOrdinal e) anchor
          (trans exact (cong Just (phaseNatEqual current anchor (trans
            (sym (cong (\seen => (==) @{the (Eq (Maybe Nat)) %search} seen (Just anchor)) exact)) accepted))))

    0 capMax : (x, y : Nat) -> (0 left : LTE x (transitionCount past)) -> (0 right : LTE y (transitionCount past)) ->
      LTE (max x y) (transitionCount past)
    capMax x y left right = case the (bit : Bool ** (x > y) = bit) ((x > y) ** Refl) of
      (False ** guard) => rewrite guard in right
      (True ** guard) => rewrite guard in left
