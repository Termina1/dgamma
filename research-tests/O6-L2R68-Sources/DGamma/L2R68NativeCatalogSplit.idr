module DGamma.L2R68NativeCatalogSplit

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R32PrefixCausality
import DGamma.L2R5RootCatalog
import DGamma.L2R68SplitAppendElem
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Partition the same native catalog at the physical append cut. The
||| suffix retains the actual prefix-width offset, not a local ordinal.
export
0 nativeCatalogSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, cut, b : SystemState name key value world error} -> {past : Transitions a cut} -> {suffix : Transitions cut b} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (before : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (after : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (entry : RootCatalogEntry name key world error value) -> (0 actual : Elem entry (scanRootCatalog 0 whole)) ->
  Either (Elem entry (scanRootCatalog 0 before)) (Elem entry (scanRootCatalog (transitionCount past) after))
nativeCatalogSplit {past} ne ke before after whole entry actual =
  splitAppendElem (scanRootCatalog 0 before) (scanRootCatalog (transitionCount past) after)
    (replace {p = Elem entry} (catalogOnNativeAppend ne ke (catalogComponent entry) before after whole) actual)
