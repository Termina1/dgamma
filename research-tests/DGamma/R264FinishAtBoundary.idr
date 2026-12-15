module DGamma.R264FinishAtBoundary

import DGamma.Calculus
import DGamma.CP3
import DGamma.R263SourceBodyCut
import DGamma.R264EqualWidthSuffix
import Data.List

%default total
%unbound_implicits off

||| On the original core ++ bundle body, a Finish cut at the core width
||| leaves exactly the original bundle, with its own start state.
public export
0 r264FinishAtBoundary : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  (core : Transitions first boundary) -> (bundle : Transitions boundary final) ->
  (cut : R263SourceBodyCut (appendTransitions core bundle) word) ->
  length word = transitionCount core ->
  the (state : SystemState name key value world error ** Transitions state final)
    (finishState cut ** sourceResidue cut) = (boundary ** bundle)
r264FinishAtBoundary core bundle cut width =
  r264EqualWidthSuffix (sourceConsumed cut) (sourceResidue cut) core bundle
    (sourceBodyExact cut) (trans (sourceConsumedCount cut) width)
