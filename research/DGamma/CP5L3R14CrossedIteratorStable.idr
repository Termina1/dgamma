module DGamma.CP5L3R14CrossedIteratorStable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7NoKeyStableObserved
import DGamma.CP5L3R14CrossedTransformOutput
import DGamma.CP5L3R14OutputCertificate
import DGamma.Metatheory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Apply R7's observation consumer at each actual stage occurrence and
||| actual foreign generated transformation on this original tape. Unlike
||| map commutation this checks the iterator's continuation and exact inverse.
public export
0 l3r14CrossedIteratorStable : (side : Bool) -> (keyEq : DecEq Void) -> {left, right : Nat} ->
  (stage : IteratorStage Nat Void Unit Void (const Unit) left (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  (other : TraceEffectTransformation Nat Void Unit Void (const Unit) right (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  (origin : EffectState Nat Void (const Unit) Unit) ->
  IteratorOutcomeStableUnder keyEq stage (runTraceEffectTransformation other) origin
l3r14CrossedIteratorStable side keyEq stage other origin =
  case l3r14CrossedTransformOutput side keyEq other origin of
    (output ** (observed, _)) => l3r7NoKeyStableObserved keyEq stage
      (runTraceEffectTransformation other) origin (Just output) observed
