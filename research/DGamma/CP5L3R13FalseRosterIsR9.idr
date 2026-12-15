module DGamma.CP5L3R13FalseRosterIsR9

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedControlWord
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Authenticate just the proof-free physical observation on one archived side.
public export
0 l3r13FalseRosterIsR9 :
  l3r13ControlRoster (the (DecEq Nat) %search) 0 [] (DPair.fst (DPair.snd (l3r7FixtureReach False))) =
  l3r9CrossedControlWord False
l3r13FalseRosterIsR9 = Refl
