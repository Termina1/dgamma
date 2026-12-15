module DGamma.R264CompareBundleCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.R263SourceBodyCut
import DGamma.R264BundleResidueClear
import DGamma.R264FinishAtBoundary
import DGamma.R264OrderFinishWidths
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Compare the actual R263 Finish cut to this particular attached
||| core/bundle boundary. At equality return the native suffix identity
||| and clearance. Strict cases retain only their coordinate witnesses.
public export
0 r264CompareBundleCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (core : Transitions first boundary) -> (bundle : Transitions boundary final) ->
  (ordered : OrderedForcedRootBundle nameEq owner core [] bundle) ->
  (cut : R263SourceBodyCut (appendTransitions core bundle) word) ->
  Either (LT (length word) (transitionCount core))
    (Either (length word = transitionCount core,
       the (state : SystemState name key value world error ** Transitions state final)
         (finishState cut ** sourceResidue cut) = (boundary ** bundle),
       NoLifecycleBy owner (sourceResidue cut))
      (LT (transitionCount core) (length word)))
r264CompareBundleCut core bundle ordered cut =
  case r264OrderFinishWidths (length word) (transitionCount core) of
    Left inside => Left inside
    Right (Left same) => Right (Left (same, r264FinishAtBoundary core bundle cut same,
      r264BundleResidueClear core bundle ordered cut same))
    Right (Right beyond) => Right (Right beyond)
