module DGamma.R264InspectAttachedCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247BundleHasNoLifecycle
import DGamma.R261AdvancePrefix
import DGamma.R263SourceBodyCut
import DGamma.R264AttachedCut
import DGamma.R264BoundFinishWidth
import DGamma.R264CompareBundleCut
import DGamma.R264ReadInteriorSource
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the actual prefix to exclude the impossible beyond-core branch.
||| Strictly inside, read the residual core; at the boundary, retain exact
||| bundle identity and clearance from the original ordered grammar.
public export
0 r264InspectAttachedCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (core : Transitions first boundary) -> (bundle : Transitions boundary final) ->
  ActorLifecycleCore nameEq owner core -> OrderedForcedRootBundle nameEq owner core [] bundle ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions core bundle) ->
  R261AdvancePrefix owner (appendTransitions core bundle) word ->
  (cut : R263SourceBodyCut (appendTransitions core bundle) word) ->
  R264AttachedCut nameEq keyEq owner core bundle cut
r264InspectAttachedCut nameEq keyEq owner core bundle grammar ordered aligned leading cut =
  case r264CompareBundleCut core bundle ordered cut of
    Left inside => R264StrictInterior (r264ReadInteriorSource nameEq keyEq owner core bundle grammar aligned cut inside)
    Right (Left (same, exact, clear)) => R264CoincidentBoundary same exact clear
    Right (Right beyond) => void (LTImpliesNotGTE beyond
      (r264BoundFinishWidth core bundle (\_, site => r247BundleHasNoLifecycle ordered site) leading))
