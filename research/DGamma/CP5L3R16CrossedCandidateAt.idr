module DGamma.CP5L3R16CrossedCandidateAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureEndpoints
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R14CrossedIndependent
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15CrossedDiscipline
import DGamma.CP5L3R16CrossedResultRejected
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Supply each premise of the exact production candidate on the authentic
||| R7 endpoints, and inspect its hypothetical result. The O21 replay helper,
||| A9, and canonical capital are not premises of this production Type.
public export
0 l3r16CrossedCandidateAt : (sideL, sideR : Bool) ->
  Not (DGamma.CP3.confluenceTheorem Nat Void (const Unit) Unit Void)
l3r16CrossedCandidateAt sideL sideR proposed =
  case l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r7FixtureReach sideL))) of
    (alignedL, totalL) => case l3r7CheckedWordCapital (DPair.snd (DPair.snd (l3r7FixtureReach sideR))) of
      (alignedR, totalR) => case l3r7FixtureEndpoints sideL of
        (_, quietL, cleanL, _, _, _, _, _) => case l3r7FixtureEndpoints sideR of
          (_, quietR, cleanR, _, _, _, _, _) => case l3r12CrossedSameInputs sideL sideR of
            (inputs ** (_, fixedCurrent)) => l3r16CrossedResultRejected sideL sideR fixedCurrent
              (proposed (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
                (MkSystemState () emptyContext) (DPair.fst (l3r7FixtureReach sideL)) (DPair.fst (l3r7FixtureReach sideR))
                (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))
                alignedL alignedR (l3r15CrossedDiscipline sideL) (l3r15CrossedDiscipline sideR)
                Refl Refl quietL quietR cleanL cleanR totalL totalR
                (l3r14CrossedIndependent sideL (the (DecEq Void) %search))
                (l3r14CrossedIndependent sideR (the (DecEq Void) %search)) inputs)
