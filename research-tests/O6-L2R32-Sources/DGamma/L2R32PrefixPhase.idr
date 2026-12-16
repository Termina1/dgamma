module DGamma.L2R32PrefixPhase

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an ORIGINAL prefix phase. The actual interval, located release,
||| earlier own life and seed stay put; only the physical suffix is extended.
||| No target phase, anchor or applicability is supplied by the caller.
export
0 appendAuthenticPrefixPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, final : SystemState name key value world error} -> {past : Transitions first cut} -> {suffix : Transitions cut final} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 base)) ->
  (0 phase : ForcedRootPhase name key world error value ne ke base entry) ->
  ForcedRootPhase name key world error value ne ke full entry
appendAuthenticPrefixPhase {name} {key} {world} {error} {value} {past} {suffix} ne ke base tail full entry member
  (MkForcedRootPhase seed seeded earlier keyTest actor start end leading core trailing owned split release act life seen observe accepted owner before last anchor bounded) =
  MkForcedRootPhase seed seedOnWhole earlier
    (trans (nativePrefixKeyForce ne ke (catalogComponent entry) base tail full (catalogOrdinal seed) (transitive (LTESucc earlier) early)) keyTest)
    actor start end leading core (appendTransitions trailing suffix) owned splitAtEnd release act life seen observe accepted owner before last
    (trans (nativePrefixAnchor ne ke (catalogComponent entry) base tail full (catalogOrdinal entry) early) anchor) bounded
  where
    0 early : LT (catalogOrdinal entry) (transitionCount past)
    early = catalogBirthBeforeEnd base entry member
    0 seedOnWhole : Elem seed (scanRootCatalog 0 full)
    seedOnWhole = replace {p = Elem seed} (sym (catalogOnNativeAppend ne ke (catalogComponent entry) base tail full))
      (include (scanRootCatalog 0 base) (scanRootCatalog (transitionCount past) tail) seeded)
      where
        0 include : (ls, rs : List (RootCatalogEntry name key world error value)) -> (0 loc : Elem seed ls) -> Elem seed (ls ++ rs)
        include [] rs loc = absurd loc
        include (_ :: ls) rs Here = Here
        include (_ :: ls) rs (There loc) = There (include ls rs loc)
    0 splitAtEnd : appendTransitions leading (appendTransitions core (appendTransitions trailing suffix)) = appendTransitions past suffix
    splitAtEnd = trans (cong (appendTransitions leading) (sym (appendTransitionsAssociative core trailing suffix)))
      (trans (sym (appendTransitionsAssociative leading (appendTransitions core trailing) suffix))
        (cong (\native => appendTransitions native suffix) split))
