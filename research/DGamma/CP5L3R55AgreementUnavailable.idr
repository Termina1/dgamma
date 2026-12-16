module DGamma.CP5L3R55AgreementUnavailable

import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Outcome agreement does not permit a missing observation to become
||| either a raised error or a successful yield.
public export
0 l3r55AgreementUnavailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {left, right : Maybe (IteratorStageOutcome name key value world error)} ->
  IteratorOutcomeAgreement name key value world error keyEq left right ->
  ((right = Nothing -> left = Nothing), (left = Nothing -> right = Nothing))
l3r55AgreementUnavailable IteratorOutcomesUndefined = (\_ => Refl, \_ => Refl)
l3r55AgreementUnavailable (IteratorFailuresAgree _) = (\prf => case prf of Refl impossible, \prf => case prf of Refl impossible)
l3r55AgreementUnavailable (IteratorSuccessfulYieldsAgree _ _) = (\prf => case prf of Refl impossible, \prf => case prf of Refl impossible)
