module DGamma.CP5L3R14CrossedTransformOutput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14ComposeOutputs
import DGamma.CP5L3R14CrossedGeneratorOutput
import DGamma.CP5L3R14OutputCertificate
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Close the observed generator family under the actual Equation-54 syntax.
public export
0 l3r14CrossedTransformOutput : (side : Bool) -> {actor : Nat} -> (keyEq : DecEq Void) ->
  (transform : TraceEffectTransformation Nat Void Unit Void (const Unit) actor
    (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  L3R14OutputCertificate keyEq (runTraceEffectTransformation transform)
l3r14CrossedTransformOutput side keyEq TraceIdentity = \origin => (origin ** (Refl, effectStateReflexive keyEq origin))
l3r14CrossedTransformOutput side keyEq (TraceGenerator generator) = l3r14CrossedGeneratorOutput side keyEq generator
l3r14CrossedTransformOutput side keyEq (TraceCompose after before) =
  l3r14ComposeOutputs keyEq (runTraceEffectTransformation after) (runTraceEffectTransformation before)
    (l3r14CrossedTransformOutput side keyEq after) (l3r14CrossedTransformOutput side keyEq before)
