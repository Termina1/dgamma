module DGamma.L2R60CheckedPhasedLifeMotion

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Evidence about two actual admitted lifecycle continuations on one
||| physical base. All forced phases are supplied for BOTH full tapes;
||| selected base anchors remain the same and literal inputs agree.
public export
record CheckedPhasedLifeMotion {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {first, cut, oldEnd, newEnd : SystemState name key value world error}
  (base : Transitions first cut) {0 oldRoster, newRoster : List name}
  (old : EmptyLeafLife ne ke oldRoster cut oldEnd)
  (new : EmptyLeafLife ne ke newRoster cut newEnd) where
  constructor MkCheckedPhasedLifeMotion
  0 lifeMotionExternal : SameExternalOrchestration ne
    (appendTransitions base (leafLifeTrace ne ke old)) (appendTransitions base (leafLifeTrace ne ke new))
  0 lifeMotionEndpoint : runtimeSnapshot oldEnd = runtimeSnapshot newEnd
  0 lifeMotionAnchor : (entry : RootCatalogEntry name key world error value) ->
    (0 present : Elem entry (scanRootCatalog 0 (nativeTrailOfChain base))) ->
    anchorOf ne ke (nativeTrailOfChain (appendTransitions base (leafLifeTrace ne ke old))) (catalogOrdinal entry) =
    anchorOf ne ke (nativeTrailOfChain (appendTransitions base (leafLifeTrace ne ke new))) (catalogOrdinal entry)
  0 lifeMotionOldPhase : (entry : RootCatalogEntry name key world error value) ->
    (0 present : Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions base (leafLifeTrace ne ke old))))) ->
    (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions base (leafLifeTrace ne ke old))) (catalogOrdinal entry)) ->
    ForcedRootPhase name key world error value ne ke (nativeTrailOfChain (appendTransitions base (leafLifeTrace ne ke old))) entry
  0 lifeMotionNewPhase : (entry : RootCatalogEntry name key world error value) ->
    (0 present : Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions base (leafLifeTrace ne ke new))))) ->
    (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions base (leafLifeTrace ne ke new))) (catalogOrdinal entry)) ->
    ForcedRootPhase name key world error value ne ke (nativeTrailOfChain (appendTransitions base (leafLifeTrace ne ke new))) entry
