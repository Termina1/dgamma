module DGamma.L2R68DispatchAppendPhase

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R32PrefixPhase
import DGamma.L2R5RootCatalog
import DGamma.L2R68LiftReachedPrefix
import DGamma.L2R68NativeCatalogSplit
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Abstract same-tape selector. The suffix callback must already justify
||| each forced suffix entry on the full trail; phase on the suffix alone
||| cannot in general read seeds from the prefix.
export
0 dispatchAppendPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, cut, b : SystemState name key value world error} -> {past : Transitions a cut} -> {suffix : Transitions cut b} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (before : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (after : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (0 phaseBefore : (chosen : RootCatalogEntry name key world error value) ->
    (0 present : Elem chosen (scanRootCatalog 0 before)) -> (0 forced : ForcedOnTrace ne ke before (catalogOrdinal chosen)) ->
    ForcedRootPhase name key world error value ne ke before chosen) ->
  (0 phaseAfter : (chosen : RootCatalogEntry name key world error value) ->
    (0 present : Elem chosen (scanRootCatalog (transitionCount past) after)) -> (0 forced : ForcedOnTrace ne ke whole (catalogOrdinal chosen)) ->
    ForcedRootPhase name key world error value ne ke whole chosen) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 whole)) ->
  (0 forced : ForcedOnTrace ne ke whole (catalogOrdinal entry)) -> ForcedRootPhase name key world error value ne ke whole entry
dispatchAppendPhase ne ke before after whole phaseBefore phaseAfter entry member forced =
  case nativeCatalogSplit ne ke before after whole entry member of
    Left inPrefix => liftReachedPrefix ne ke before after whole phaseBefore entry inPrefix forced
    Right inSuffix => phaseAfter entry inSuffix forced
