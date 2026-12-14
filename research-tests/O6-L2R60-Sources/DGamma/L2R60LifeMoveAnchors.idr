module DGamma.L2R60LifeMoveAnchors

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R26WordBirth
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R35LeafSuffix

%default total
%unbound_implicits off

||| Equality of the actual anchor read at each selected physical base entry
||| after two different native lifecycle continuations on that SAME base.
||| No equality between the extended catalogs is asserted.
export
0 lifeMoveAnchors : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, cut, oldEnd, newEnd : SystemState name key value world error} ->
  (past : Transitions first cut) -> {0 oldRoster, newRoster : List name} ->
  (old : EmptyLeafLife ne ke oldRoster cut oldEnd) -> (new : EmptyLeafLife ne ke newRoster cut newEnd) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 seated : Elem entry (scanRootCatalog 0 (nativeTrailOfChain past))) ->
  anchorOf ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke old))) (catalogOrdinal entry) =
  anchorOf ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new))) (catalogOrdinal entry)
lifeMoveAnchors ne ke comp past old new entry seated = trans (keeps old) (sym (keeps new))
  where
    0 keeps : {0 end : SystemState name key value world error} -> {0 roster : List name} ->
      (run : EmptyLeafLife ne ke roster cut end) ->
      anchorOf ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke run))) (catalogOrdinal entry) =
      anchorOf ne ke (nativeTrailOfChain past) (catalogOrdinal entry)
    keeps run = nativePrefixAnchor ne ke comp (nativeTrailOfChain past) (nativeTrailOfChain (leafLifeTrace ne ke run))
      (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke run))) (catalogOrdinal entry)
      (catalogBirthBeforeEnd (nativeTrailOfChain past) entry seated)
