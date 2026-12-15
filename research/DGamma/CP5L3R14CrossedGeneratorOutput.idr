module DGamma.CP5L3R14CrossedGeneratorOutput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14IteratorForwardOutput
import DGamma.CP5L3R14IteratorInverseOutput
import DGamma.CP5L3R14NativeForwardOutput
import DGamma.CP5L3R14OutputCertificate
import DGamma.Metatheory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust the three sorts of native generator at occurrences of exactly
||| one of the two L3R7 tapes. No other tape is admitted here.
public export
0 l3r14CrossedGeneratorOutput : (side : Bool) -> {actor : Nat} -> (keyEq : DecEq Void) ->
  (generator : TraceEffectGenerator Nat Void Unit Void (const Unit) actor
    (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  L3R14OutputCertificate keyEq (traceGeneratorMap generator)
l3r14CrossedGeneratorOutput side keyEq (ActualForwardGenerator before afterState ne ke action tag checked occurs matches) =
  l3r14NativeForwardOutput keyEq (Fired {before} {afterState} ne ke action tag checked)
l3r14CrossedGeneratorOutput side keyEq (IteratorForwardGenerator stage) =
  l3r14IteratorForwardOutput keyEq stage
l3r14CrossedGeneratorOutput side keyEq (IteratorYieldedGenerator stage birth) =
  l3r14IteratorInverseOutput keyEq stage birth
