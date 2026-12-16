module DGamma.L2R77CatalogOldCross

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R18NativePassage
import DGamma.L2R26WordBirth
import DGamma.L2R77CatalogAcrossCut
import DGamma.L2R77CatalogNativeHead

%default total
%unbound_implicits off

||| On the original order, a genuinely root-catalog-silent crossed edge
||| advances the physical slot, but does not advance the catalog rank.
export
0 catalogOldCross : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (geometry : NativeRootPassage name key world error value old new) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (0 quiet : (at : Nat) -> (rows : List (RootCatalogEntry name key world error value)) ->
     rootCatalogStep at (passageCrossed geometry) rows = rows) ->
  scanRootCatalog 0 trail = scanRootCatalog 0 (nativeTrailOfChain (passagePrefix geometry)) ++
    MkRootCatalogEntry (S (transitionCount (passagePrefix geometry))) (passageRoot geometry) (passageComponent geometry) ::
      scanRootCatalog (S (S (transitionCount (passagePrefix geometry)))) (nativeTrailOfChain (passageOldTail geometry))
catalogOldCross ne ke geometry trail quiet =
  trans (catalogAcrossCut ne ke (passageComponent geometry) (passagePrefix geometry)
    (MoreTransitions (passageOldCross geometry) (MoreTransitions (passageOldRoot geometry) (passageOldTail geometry)))
    trail (passageOldSplit geometry)) (cong (scanRootCatalog 0 (nativeTrailOfChain (passagePrefix geometry)) ++) afterCut)
  where
    0 afterCut : scanRootCatalog (transitionCount (passagePrefix geometry))
      (nativeTrailOfChain (MoreTransitions (passageOldCross geometry) (MoreTransitions (passageOldRoot geometry) (passageOldTail geometry)))) =
      MkRootCatalogEntry (S (transitionCount (passagePrefix geometry))) (passageRoot geometry) (passageComponent geometry) ::
        scanRootCatalog (S (S (transitionCount (passagePrefix geometry)))) (nativeTrailOfChain (passageOldTail geometry))
    afterCut = trans (catalogNativeHead (passageOldCross geometry) (MoreTransitions (passageOldRoot geometry) (passageOldTail geometry))
      (transitionCount (passagePrefix geometry)))
      (rewrite passageOldCrossAction geometry in
       trans (quiet (transitionCount (passagePrefix geometry)) _)
         (trans (catalogNativeHead (passageOldRoot geometry) (passageOldTail geometry) (S (transitionCount (passagePrefix geometry))))
           (rewrite passageOldRootAction geometry in Refl)))
