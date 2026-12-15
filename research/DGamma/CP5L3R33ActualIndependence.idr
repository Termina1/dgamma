module DGamma.CP5L3R33ActualIndependence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7NoKeyEffectsEqual
import DGamma.CP5L3R7NoKeyStableObserved
import DGamma.CP5L3R7NoKeyTransformationsTotal
import DGamma.CP5L3R14OutputCertificate
import DGamma.CP5L3R14OutputsCommute
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact two original independences. For each native generator, obtain its
||| effect result at the actual observation, then use both commutation and
||| iterator-stability consumers. This is not a generic host theorem.
public export
0 l3r33ActualIndependence : (keyEq : DecEq Void) ->
  ( TraceIndependent Nat Void Unit Void (const Unit) keyEq (DPair.fst (DPair.snd (l3r21RetainedReach True))),
    TraceIndependent Nat Void Unit Void (const Unit) keyEq (rightTape l3r33ActualFork) )
l3r33ActualIndependence keyEq =
  ( MkTraceIndependent
      (\_, _, _, first, second => l3r14OutputsCommute keyEq (runTraceEffectTransformation first)
        (runTraceEffectTransformation second) (outputL first) (outputL second))
      (\_, _, _, stage, other, origin => case outputL other origin of
        (after ** (observed, _)) => l3r7NoKeyStableObserved keyEq stage
          (runTraceEffectTransformation other) origin (Just after) observed),
    MkTraceIndependent
      (\_, _, _, first, second => l3r14OutputsCommute keyEq (runTraceEffectTransformation first)
        (runTraceEffectTransformation second) (outputR first) (outputR second))
      (\_, _, _, stage, other, origin => case outputR other origin of
        (after ** (observed, _)) => l3r7NoKeyStableObserved keyEq stage
          (runTraceEffectTransformation other) origin (Just after) observed) )
  where
    0 outputL : {actor : Nat} ->
      (transform : TraceEffectTransformation Nat Void Unit Void (const Unit) actor
        (DPair.fst (DPair.snd (l3r21RetainedReach True)))) ->
      L3R14OutputCertificate keyEq (runTraceEffectTransformation transform)
    outputL transform origin = case l3r7NoKeyTransformationsTotal transform origin of
      (after ** observed) => (after ** (observed, l3r7NoKeyEffectsEqual keyEq after origin))

    0 outputR : {actor : Nat} ->
      (transform : TraceEffectTransformation Nat Void Unit Void (const Unit) actor (rightTape l3r33ActualFork)) ->
      L3R14OutputCertificate keyEq (runTraceEffectTransformation transform)
    outputR transform origin = case l3r7NoKeyTransformationsTotal transform origin of
      (after ** observed) => (after ** (observed, l3r7NoKeyEffectsEqual keyEq after origin))
