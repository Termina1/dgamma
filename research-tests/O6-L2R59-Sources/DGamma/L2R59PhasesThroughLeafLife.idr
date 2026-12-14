module DGamma.L2R59PhasesThroughLeafLife

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R32PrefixPhase
import DGamma.L2R35LeafSuffix
import DGamma.L2R59LeafLifeCatalog

%default total
%unbound_implicits off

||| Preserve the whole forced-phase family across a checked Begin/Finish
||| suffix. A force on the enlarged native tape restricts to the old
||| least-closure derivation at the same ordinal. The actual old phase is
||| then extended, including its owned core, release and inherited anchor.
export
0 phasesThroughLeafLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, cut, final : SystemState name key value world error} -> {past : Transitions first cut} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  {0 roster : List name} -> (life : EmptyLeafLife ne ke roster cut final) ->
  (0 before : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (scanRootCatalog 0 base)) ->
    (0 forced : ForcedOnTrace ne ke base (catalogOrdinal entry)) ->
    ForcedRootPhase name key world error value ne ke base entry) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life))))) ->
  (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life))) (catalogOrdinal entry)) ->
  ForcedRootPhase name key world error value ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life))) entry
phasesThroughLeafLife {name} {key} {world} {error} {value} {cut} {final} {past} ne ke comp base life before entry member forced =
  appendAuthenticPrefixPhase ne ke base suffixTape fullTape entry earlier
    (before entry earlier (fst (nativePrefixForceAgreement ne ke comp base suffixTape fullTape (catalogOrdinal entry)
      (catalogBirthBeforeEnd base entry earlier)) forced))
  where
    0 suffixTape : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (leafLifeTrace ne ke life)
    suffixTape = nativeTrailOfChain (leafLifeTrace ne ke life)

    0 fullTape : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions past (leafLifeTrace ne ke life))
    fullTape = nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life))

    0 keepOnlyBase : (entries : List (RootCatalogEntry name key world error value)) ->
      (0 present : Elem entry (entries ++ scanRootCatalog (transitionCount past) suffixTape)) -> Elem entry entries
    keepOnlyBase [] present = absurd (replace {p = Elem entry} (checkedLeafLifeCatalogEmpty ne ke (transitionCount past) life) present)
    keepOnlyBase (_ :: entries) Here = Here
    keepOnlyBase (_ :: entries) (There later) = There (keepOnlyBase entries later)

    0 earlier : Elem entry (scanRootCatalog 0 base)
    earlier = keepOnlyBase (scanRootCatalog 0 base)
      (replace {p = Elem entry} (catalogOnNativeAppend ne ke comp base suffixTape fullTape) member)
