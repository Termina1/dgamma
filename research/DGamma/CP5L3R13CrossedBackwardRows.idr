module DGamma.CP5L3R13CrossedBackwardRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ControlRowTransport
import DGamma.CP5L3R13CrossedRosterExact
import DGamma.CP5L3R13ThreeRowTransport
import DGamma.CP5L3R13UseObservedControlRows
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Site 11 fixes (3,8), site 12 sends (2,4) to (1,2), and site 13
||| sends (1,2) to (2,4). All three real observations are retirements.
public export
0 l3r13CrossedBackwardRows :
  L3R13ControlRowTransport (generationBackward (snd l3r7SiblingRenamings))
    (l3r13ControlRoster (the (DecEq Nat) %search) 0 [] (DPair.fst (DPair.snd (l3r7FixtureReach True))))
    (l3r13ControlRoster (the (DecEq Nat) %search) 0 [] (DPair.fst (DPair.snd (l3r7FixtureReach False))))
l3r13CrossedBackwardRows = l3r13UseObservedControlRows {stampMap = generationBackward (snd l3r7SiblingRenamings)}
   (l3r13CrossedRosterExact True) (l3r13CrossedRosterExact False)
  (l3r13ThreeRowTransport (generationBackward (snd l3r7SiblingRenamings)) Refl Refl Refl)
