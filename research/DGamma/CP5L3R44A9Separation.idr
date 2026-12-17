module DGamma.CP5L3R44A9Separation

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R13CrossedAcceptedA9
import DGamma.CP5L3R16CrossedIdentityInputs
import DGamma.CP5L3R37CrossedIdentitySeparation
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44R16IdentityDemand
import DGamma.CP5L3R44RejectR16Crossed
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the original words, portable admission is not ordered A9. The
||| identity input admits portable and refutes A9; at the distinct crossed
||| input genuine A9 holds and portable admission fails on birth payload.
public export
0 l3r44A9Separation :
  ( (L3R43PortableStaticDemand (DPair.fst (l3r16CrossedIdentityInputs False True)),
     Not (GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
       (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
       (generatedGenerationBijection (DPair.fst (l3r16CrossedIdentityInputs False True))))),
    (GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
       (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
       (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))),
     Not (L3R43PortableStaticDemand (DPair.fst (l3r12CrossedSameInputs False True)))))
l3r44A9Separation =
  ((l3r44R16IdentityDemand, snd l3r37CrossedIdentitySeparation),
   (l3r13CrossedAcceptedA9, l3r44RejectR16Crossed))
