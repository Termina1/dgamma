module DGamma.CP5L3R28CrossedRegistration

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedNativeLeg
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R12RegisterNativeLegs
import DGamma.CP5L3R28RightNativeLeg
import DGamma.CP5L3R28RightReach
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine bilateral CP3 tree on the actual original left and new right.
||| Generated births are discarded by their own native closing evidence.
public export
0 l3r28CrossedRegistration : RegistrationCorrespondenceByGeneration
  (the (DecEq Nat) %search) (snd l3r7SiblingRenamings)
  (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))
l3r28CrossedRegistration = l3r12RegisterNativeLegs (snd l3r7SiblingRenamings)
  (l3r12CrossedNativeLeg False) l3r28RightNativeLeg
