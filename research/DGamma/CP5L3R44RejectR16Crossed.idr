module DGamma.CP5L3R44RejectR16Crossed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R32RejectR16CrossedBirthLengths
import DGamma.CP5L3R37LengthsFromBirths
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44PortableBirths
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual crossed-map input fails portable static admission at the
||| literal births 1@2 and 2@4, not at a parent or a Retire condition.
public export
0 l3r44RejectR16Crossed : Not (L3R43PortableStaticDemand (DPair.fst (l3r12CrossedSameInputs False True)))
l3r44RejectR16Crossed demand = l3r32RejectR16CrossedBirthLengths
  (l3r37LengthsFromBirths (l3r44PortableBirths demand))
