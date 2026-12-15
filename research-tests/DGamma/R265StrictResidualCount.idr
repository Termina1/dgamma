module DGamma.R265StrictResidualCount

import DGamma.Calculus
import DGamma.CP3
import DGamma.R236NativeTape
import DGamma.R263SourceBodyCut
import DGamma.R264CoreCut
import DGamma.R264InteriorSource
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Arithmetic consequence of the exact native decomposition. This
||| supplies only the branch exclusion, not a head or its evidence.
public export
0 r265StrictResidualCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, boundary, final : SystemState name key value world error} ->
  {word : List (Action name key value world error, RuleTag)} ->
  {core : Transitions first boundary} -> {bundle : Transitions boundary final} ->
  {cut : R263SourceBodyCut (appendTransitions core bundle) word} ->
  (inside : R264InteriorSource nameEq keyEq owner core bundle cut) ->
  Not (transitionCount (coreResidue (innerCoreCut inside)) = Z)
r265StrictResidualCount {word} inside zeroWidth =
  void (LTImpliesNotGTE (beforeBoundary inside) (replace {p = \n => LTE n (length word)}
    (sym (trans (cong transitionCount (sym (coreCutExact (innerCoreCut inside))))
      (trans (r236NativeAppendCount (coreConsumed (innerCoreCut inside)) (coreResidue (innerCoreCut inside)))
        (trans (cong (transitionCount (coreConsumed (innerCoreCut inside)) +) zeroWidth)
          (trans (plusZeroRightNeutral _) (coreConsumedWidth (innerCoreCut inside))))))) reflexive))
