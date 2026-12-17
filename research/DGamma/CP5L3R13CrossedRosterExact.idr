module DGamma.CP5L3R13CrossedRosterExact

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import Data.List
import Data.Maybe
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R9CrossedControlWord
import DGamma.CP5L3R9CrossedControlWordsExact
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13FalseRosterIsR9
import DGamma.CP5L3R13TrueRosterIsR9
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the prior actual R9 observations; the three physical rows include
||| neither the external root retirement nor any other omitted A9 occurrence.
public export
0 l3r13CrossedRosterExact : (side : Bool) ->
  l3r13ControlRoster (the (DecEq Nat) %search) 0 [] (DPair.fst (DPair.snd (l3r7FixtureReach side))) =
  [(11, False, MkRegistrationGeneration 3 8),
   (12, False, if side then MkRegistrationGeneration 2 4 else MkRegistrationGeneration 1 2),
   (13, False, if side then MkRegistrationGeneration 1 2 else MkRegistrationGeneration 2 4)]
l3r13CrossedRosterExact False = trans l3r13FalseRosterIsR9 (fst l3r9CrossedControlWordsExact)
l3r13CrossedRosterExact True = trans l3r13TrueRosterIsR9 (snd l3r9CrossedControlWordsExact)
