module DGamma.R264BundleResidueClear

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247BundleHasNoLifecycle
import DGamma.R263SourceBodyCut
import DGamma.R264FinishAtBoundary
import DGamma.R264ClearFromOccurrences
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic bundle is lifecycle-clear even if it has native root
||| controls. Transport that fact only at the identical dependent cut.
public export
0 r264BundleResidueClear : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (core : Transitions first boundary) -> (bundle : Transitions boundary final) ->
  (ordered : OrderedForcedRootBundle nameEq owner core [] bundle) ->
  (cut : R263SourceBodyCut (appendTransitions core bundle) word) ->
  length word = transitionCount core -> NoLifecycleBy owner (sourceResidue cut)
r264BundleResidueClear {owner} core bundle ordered cut width =
  replace {p = \suffix => NoLifecycleBy owner (DPair.snd suffix)}
    (sym (r264FinishAtBoundary core bundle cut width))
    (r264ClearFromOccurrences bundle (\_, site => r247BundleHasNoLifecycle ordered site))
