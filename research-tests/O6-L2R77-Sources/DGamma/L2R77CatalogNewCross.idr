module DGamma.L2R77CatalogNewCross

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

||| On the reached order, the first edge at the shared cut contributes
||| the exact Root payload. The actual crossed successor adds no root.
export
0 catalogNewCross : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (geometry : NativeRootPassage name key world error value old new) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (0 quiet : (at : Nat) -> (rows : List (RootCatalogEntry name key world error value)) ->
     rootCatalogStep at (passageCrossed geometry) rows = rows) ->
  scanRootCatalog 0 trail = scanRootCatalog 0 (nativeTrailOfChain (passagePrefix geometry)) ++
    MkRootCatalogEntry (transitionCount (passagePrefix geometry)) (passageRoot geometry) (passageComponent geometry) ::
      scanRootCatalog (S (S (transitionCount (passagePrefix geometry)))) (nativeTrailOfChain (passageNewTail geometry))
catalogNewCross ne ke geometry trail quiet =
  trans (catalogAcrossCut ne ke (passageComponent geometry) (passagePrefix geometry)
    (MoreTransitions (passageNewRoot geometry) (MoreTransitions (passageNewCross geometry) (passageNewTail geometry)))
    trail (passageNewSplit geometry)) (cong (scanRootCatalog 0 (nativeTrailOfChain (passagePrefix geometry)) ++) afterCut)
  where
    0 afterCut : scanRootCatalog (transitionCount (passagePrefix geometry))
      (nativeTrailOfChain (MoreTransitions (passageNewRoot geometry) (MoreTransitions (passageNewCross geometry) (passageNewTail geometry)))) =
      MkRootCatalogEntry (transitionCount (passagePrefix geometry)) (passageRoot geometry) (passageComponent geometry) ::
        scanRootCatalog (S (S (transitionCount (passagePrefix geometry)))) (nativeTrailOfChain (passageNewTail geometry))
    afterCut = trans (catalogNativeHead (passageNewRoot geometry) (MoreTransitions (passageNewCross geometry) (passageNewTail geometry))
      (transitionCount (passagePrefix geometry)))
      (rewrite passageNewRootAction geometry in
       cong (MkRootCatalogEntry (transitionCount (passagePrefix geometry)) (passageRoot geometry) (passageComponent geometry) ::)
         (trans (catalogNativeHead (passageNewCross geometry) (passageNewTail geometry) (S (transitionCount (passagePrefix geometry))))
           (rewrite passageNewCrossAction geometry in quiet (S (transitionCount (passagePrefix geometry))) _)))
