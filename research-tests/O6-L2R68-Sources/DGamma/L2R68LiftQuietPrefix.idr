module DGamma.L2R68LiftQuietPrefix

import DGamma.CP5AvailabilityAwarePlacement
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R32PrefixPhase
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R5RootCatalog
import DGamma.L2R68LiftReachedPrefix
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the reached whole-prefix family on the same returned native
||| prefix. No suffix callback or standalone closed family is inferred.
export
0 liftQuietPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, cut, b : SystemState name key value world error} -> {past : Transitions a cut} -> {suffix : Transitions cut b} ->
  {roots : List (name, Component key value world error)} -> {anchor : Nat} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (reached : QuietPrefixReachedPhases name key world error value ne ke roots past anchor) ->
  (after : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 (reachedTape reached))) ->
  (0 forced : ForcedOnTrace ne ke whole (catalogOrdinal entry)) -> ForcedRootPhase name key world error value ne ke whole entry
liftQuietPrefix ne ke reached after whole =
  liftReachedPrefix ne ke (reachedTape reached) after whole (reachedWholeForcedFamily reached)
