module DGamma.CP5L3R28RightIndependent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7NoKeyEffectsEqual
import DGamma.CP5L3R7NoKeyStableObserved
import DGamma.CP5L3R7NoKeyTransformationsTotal
import DGamma.CP5L3R14OutputCertificate
import DGamma.CP5L3R14OutputsCommute
import DGamma.CP5L3R28RightReach
import DGamma.Metatheory
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Prove independence for all actual generators of the extended right
||| tape, including both new forward maps, with arbitrary effect origins.
public export
0 l3r28RightIndependent : (keyEq : DecEq Void) ->
  TraceIndependent Nat Void Unit Void (const Unit) keyEq (DPair.fst (DPair.snd l3r28RightReach))
l3r28RightIndependent keyEq = MkTraceIndependent
  (\_, _, _, leftT, rightT => l3r14OutputsCommute keyEq
    (runTraceEffectTransformation leftT) (runTraceEffectTransformation rightT) (output leftT) (output rightT))
  (\_, _, _, stage, other, origin => case output other origin of
    (after ** (observed, _)) => l3r7NoKeyStableObserved keyEq stage
      (runTraceEffectTransformation other) origin (Just after) observed)
  where
    0 output : {actor : Nat} ->
      (transform : TraceEffectTransformation Nat Void Unit Void (const Unit) actor (DPair.fst (DPair.snd l3r28RightReach))) ->
      L3R14OutputCertificate keyEq (runTraceEffectTransformation transform)
    output transform origin = case l3r7NoKeyTransformationsTotal transform origin of
      (after ** observed) => (after ** (observed, l3r7NoKeyEffectsEqual keyEq after origin))
