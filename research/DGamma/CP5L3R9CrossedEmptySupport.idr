module DGamma.CP5L3R9CrossedEmptySupport

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.Core
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The two original endpoints have no supported names. This is compatible
||| with the real raw child of actor 1 that prevents its vestigial arm.
export
0 l3r9CrossedEmptySupport : (order : Bool) ->
  supportSet {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (DPair.fst (l3r7FixtureReach order)) = []
l3r9CrossedEmptySupport False = Refl
l3r9CrossedEmptySupport True = Refl
