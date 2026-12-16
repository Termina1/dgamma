module DGamma.CP5L3R13CrossedAuthenticA9

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R13AssemblePhysicalA9
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ControlRowTransport
import DGamma.CP5L3R13CrossedBackwardRows
import DGamma.CP5L3R13CrossedForwardRows
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine A9 at the fixed sibling-generation bijection on the two native
||| originals, not on their reduced or canonical schedules.
public export
0 l3r13CrossedAuthenticA9 :
  GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
    (snd l3r7SiblingRenamings)
l3r13CrossedAuthenticA9 = l3r13AssemblePhysicalA9 (the (DecEq Nat) %search)
  (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
  (snd l3r7SiblingRenamings) l3r13CrossedForwardRows l3r13CrossedBackwardRows
