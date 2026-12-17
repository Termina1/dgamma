module DGamma.L2R62LeafRootEntryMembership

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R26WordBirth
import DGamma.L2R32PrefixCausality
import DGamma.L2R35LeafSuffix
import DGamma.L2R59LeafLifeCatalog

%default total
%unbound_implicits off

||| For a selected catalog entry, membership transfers in both directions
||| through a checked lifecycle-only suffix. This proof neither states
||| nor needs equality of the complete computed catalogs.
export
0 leafRootEntryMembership : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {0 roster : List name} -> {first, cut, end : SystemState name key value world error} ->
  (past : Transitions first cut) -> (life : EmptyLeafLife ne ke roster cut end) ->
  (entry : RootCatalogEntry name key world error value) ->
  (Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life)))) ->
     Elem entry (scanRootCatalog 0 (nativeTrailOfChain past)),
   Elem entry (scanRootCatalog 0 (nativeTrailOfChain past)) ->
     Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life)))))
leafRootEntryMembership {name} {key} {world} {error} {value} ne ke comp past life entry =
  (\member => baseOnly (scanRootCatalog 0 (nativeTrailOfChain past)) (replace {p = Elem entry} pieces member),
   \member => replace {p = Elem entry} (sym pieces) (fromBase (scanRootCatalog 0 (nativeTrailOfChain past)) member))
  where
    0 pieces : scanRootCatalog 0 (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life))) =
      scanRootCatalog 0 (nativeTrailOfChain past) ++ scanRootCatalog (transitionCount past) (nativeTrailOfChain (leafLifeTrace ne ke life))
    pieces = catalogOnNativeAppend ne ke comp (nativeTrailOfChain past) (nativeTrailOfChain (leafLifeTrace ne ke life))
      (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life)))

    0 baseOnly : (xs : List (RootCatalogEntry name key world error value)) ->
      Elem entry (xs ++ scanRootCatalog (transitionCount past) (nativeTrailOfChain (leafLifeTrace ne ke life))) -> Elem entry xs
    baseOnly [] member = absurd (replace {p = Elem entry} (checkedLeafLifeCatalogEmpty ne ke (transitionCount past) life) member)
    baseOnly (_ :: _) Here = Here
    baseOnly (_ :: xs) (There more) = There (baseOnly xs more)

    0 fromBase : (xs : List (RootCatalogEntry name key world error value)) -> Elem entry xs ->
      Elem entry (xs ++ scanRootCatalog (transitionCount past) (nativeTrailOfChain (leafLifeTrace ne ke life)))
    fromBase (_ :: _) Here = Here
    fromBase (_ :: xs) (There more) = There (fromBase xs more)
