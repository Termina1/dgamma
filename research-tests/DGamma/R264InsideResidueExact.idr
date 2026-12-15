module DGamma.R264InsideResidueExact

import DGamma.Calculus
import DGamma.CP3
import DGamma.R263SourceBodyCut
import DGamma.R264CoreCut
import DGamma.R264EqualWidthSuffix
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The observed remainder is the separate residual core followed by the
||| unchanged original bundle, with exactly the residual core's start state.
public export
0 r264InsideResidueExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (core : Transitions first boundary) -> (bundle : Transitions boundary final) ->
  (cut : R263SourceBodyCut (appendTransitions core bundle) word) ->
  (inside : R264CoreCut nameEq owner core (length word)) ->
  the (state : SystemState name key value world error ** Transitions state final)
    (finishState cut ** sourceResidue cut) = (innerState inside ** appendTransitions (coreResidue inside) bundle)
r264InsideResidueExact core bundle cut inside =
  r264EqualWidthSuffix (sourceConsumed cut) (sourceResidue cut)
    (coreConsumed inside) (appendTransitions (coreResidue inside) bundle)
    (trans (sourceBodyExact cut) (sym (trans
      (sym (appendTransitionsAssociative (coreConsumed inside) (coreResidue inside) bundle))
      (cong (\segment => appendTransitions segment bundle) (coreCutExact inside)))))
    (trans (sourceConsumedCount cut) (sym (coreConsumedWidth inside)))
