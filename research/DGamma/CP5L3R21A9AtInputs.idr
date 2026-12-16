module DGamma.CP5L3R21A9AtInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21ActualA9
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the separately constructed A9 proof at the historical map of the
||| actual old CP3 same-inputs record, without using selector evidence.
public export
0 l3r21A9AtInputs : GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
  (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))
  (generatedGenerationBijection (DPair.fst l3r21SameInputs))
l3r21A9AtInputs = replace {p = GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
  (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))}
  (sym (fst (DPair.snd l3r21SameInputs))) l3r21ActualA9
