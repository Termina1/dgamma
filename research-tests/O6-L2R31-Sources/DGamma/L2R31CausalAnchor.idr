module DGamma.L2R31CausalAnchor

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7CatalogBirth
import DGamma.L2R7Classifier
import DGamma.L2R13PhaseEntry
import DGamma.L2R13ForcedAnchor
import DGamma.L2R23SelectedMaximum
import DGamma.L2R27ReleaseMaximum
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual fold cannot put an exclusive cut after a strict common cap.
export
0 boundedExclusiveMaximum : (cap : Nat) -> (items : List Nat) ->
  (0 each : (n : Nat) -> (0 present : Elem n items) -> LT n cap) ->
  (cut : Nat) -> (0 exact : lastReleaseCut items = Just cut) -> LTE cut cap
boundedExclusiveMaximum cap items each cut exact =
  case phaseMaximumIndex items cut exact of
    (hit, exclusive) => replace {p = \val => LTE val cap} exclusive (each (pred cut) hit)

||| Causality for the native scanner, with no phase-acceptance hypothesis.
||| Every retained seed is at or before the query, and every hit is strictly
||| before that seed's own cutoff, including on scans of the whole trace.
export
0 anchorDoesNotSeeFuture : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (ordinal, cut : Nat) -> (0 exact : anchorOf ne ke trail ordinal = Just cut) -> LTE cut ordinal
anchorDoesNotSeeFuture {name} {key} {world} {error} {value} ne ke trail ordinal cut exact =
  boundedExclusiveMaximum ordinal (concatMap scan (filter keep inventory))
    (nativeFlattenBound scan (\n => LT n ordinal) (filter keep inventory) preceding) cut exact
  where
    0 inventory : List (RootCatalogEntry name key world error value)
    inventory = scanRootCatalog 0 trail
    keep : RootCatalogEntry name key world error value -> Bool
    keep item = catalogOrdinal item <= ordinal
    scan : RootCatalogEntry name key world error value -> List Nat
    scan item = scanReleaseOrdinals ne ke (catalogComponent item) 0 (catalogOrdinal item) trail
    0 preceding : (item : RootCatalogEntry name key world error value) ->
      (0 kept : Elem item (filter keep inventory)) -> (n : Nat) -> (0 hit : Elem n (scan item)) -> LT n ordinal
    preceding item kept n hit = transitive
      (releaseMemberStrictlyBefore ne ke (catalogComponent item) 0 (catalogOrdinal item) trail n hit)
      (lteReflectsLTE (catalogOrdinal item) ordinal
        (trans (sym (leToLte (catalogOrdinal item) ordinal)) (witnessedFilterTest keep inventory item kept)))

||| A prefix member's absolute birth is inside the prefix, not at its end.
export
0 catalogBirthBeforeEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 trail)) ->
  LT (catalogOrdinal entry) (transitionCount run)
catalogBirthBeforeEnd {run} trail entry member = inspect (scanCatalogBirth 0 trail entry member)
  where
    0 inspect : CatalogBirthAt name key world error value entry 0 run -> LT (catalogOrdinal entry) (transitionCount run)
    inspect (MkCatalogBirthAt occurrence exact) =
      replace {p = \n => LT n (transitionCount run)} (sym exact) (locatedBirthBound occurrence)

||| A root born before the physical cut cannot have that later anchor.
export
0 earlierOrdinalRejectsAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (ordinal, cut : Nat) -> (0 early : LT ordinal cut) -> (anchorOf ne ke trail ordinal == Just cut) = False
earlierOrdinalRejectsAnchor ne ke trail ordinal cut early = observe (anchorOf ne ke trail ordinal) Refl
  where
    0 observe : (result : Maybe Nat) -> (0 actual : anchorOf ne ke trail ordinal = result) -> (result == Just cut) = False
    observe Nothing actual = Refl
    observe (Just seen) actual = branch (seen == cut) Refl
      where
        0 branch : (bit : Bool) -> (0 equal : (seen == cut) = bit) -> bit = False
        branch False equal = Refl
        branch True equal = void (succNotLTEpred (transitive early
          (anchorDoesNotSeeFuture ne ke trail ordinal cut (trans actual (cong Just (phaseNatEqual seen cut equal))))))
