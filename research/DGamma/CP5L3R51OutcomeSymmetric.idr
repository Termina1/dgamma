module DGamma.CP5L3R51OutcomeSymmetric

import DGamma.Coeffects
import DGamma.Core
import DGamma.CP4RecoveryForeignCommute
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| Reverse the comparison, not the physical transformations. Defined and
||| undefined map comparisons use the existing effect-state equivalence.
public export
0 l3r51OutcomeSymmetric :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {l, r : Maybe (IteratorStageOutcome name key value world error)} ->
  IteratorOutcomeAgreement name key value world error keyEq l r ->
  IteratorOutcomeAgreement name key value world error keyEq r l
l3r51OutcomeSymmetric IteratorOutcomesUndefined = IteratorOutcomesUndefined
l3r51OutcomeSymmetric (IteratorFailuresAgree same) = IteratorFailuresAgree (sym same)
l3r51OutcomeSymmetric {keyEq} (IteratorSuccessfulYieldsAgree same related) =
  IteratorSuccessfulYieldsAgree (sym same)
    (\input => partialSymmetric (EffectStateEquivalence keyEq) (related input))
