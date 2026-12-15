module DGamma.L2R68LiftReachedPrefix

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R32PrefixPhase
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Restrict closure to the actual prefix and invoke its erased native
||| phase callback. Then extend the resulting phase on the same prefix.
export
0 liftReachedPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, cut, b : SystemState name key value world error} -> {past : Transitions a cut} -> {suffix : Transitions cut b} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (before : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (after : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (0 phaseBefore : (chosen : RootCatalogEntry name key world error value) ->
    (0 present : Elem chosen (scanRootCatalog 0 before)) -> (0 forced : ForcedOnTrace ne ke before (catalogOrdinal chosen)) ->
    ForcedRootPhase name key world error value ne ke before chosen) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 before)) ->
  (0 forced : ForcedOnTrace ne ke whole (catalogOrdinal entry)) -> ForcedRootPhase name key world error value ne ke whole entry
liftReachedPrefix ne ke before after whole phaseBefore entry member forced =
  appendAuthenticPrefixPhase ne ke before after whole entry member
    (phaseBefore entry member (fst (nativePrefixForceAgreement ne ke (catalogComponent entry) before after whole
      (catalogOrdinal entry) (catalogBirthBeforeEnd before entry member)) forced))
