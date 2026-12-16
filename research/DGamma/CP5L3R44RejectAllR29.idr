module DGamma.CP5L3R44RejectAllR29

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R32RejectAllR29BirthLengths
import DGamma.CP5L3R37LengthsFromBirths
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R44PortableBirths
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All admitted histories/maps on the original R29 tapes at their fixture
||| dictionaries fail the birth projection. No Remove coverage is used.
public export
0 l3r44RejectAllR29 :
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))) ->
  Not (L3R43PortableStaticDemand inputs)
l3r44RejectAllR29 inputs demand = l3r32RejectAllR29BirthLengths inputs
  (l3r37LengthsFromBirths (l3r44PortableBirths demand))
