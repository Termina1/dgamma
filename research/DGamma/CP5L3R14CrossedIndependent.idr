module DGamma.CP5L3R14CrossedIndependent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedIteratorStable
import DGamma.CP5L3R14CrossedTransformOutput
import DGamma.CP5L3R14OutputsCommute
import DGamma.Metatheory
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine Equation-55 independence on each original crossed tape, with
||| actual arbitrary-origin yielded inverses and iterator continuation laws.
public export
0 l3r14CrossedIndependent : (side : Bool) -> (keyEq : DecEq Void) ->
  TraceIndependent Nat Void Unit Void (const Unit) keyEq (DPair.fst (DPair.snd (l3r7FixtureReach side)))
l3r14CrossedIndependent side keyEq = MkTraceIndependent
  (\_, _, _, leftT, rightT => l3r14OutputsCommute keyEq
    (runTraceEffectTransformation leftT) (runTraceEffectTransformation rightT)
    (l3r14CrossedTransformOutput side keyEq leftT) (l3r14CrossedTransformOutput side keyEq rightT))
  (\_, _, _, stage, other, origin => l3r14CrossedIteratorStable side keyEq stage other origin)
