module DGamma.CP5L3R11CrossedOneTwoPrograms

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
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native endpoint observations, not the sizes of detached catalog entries.
||| Row 1 has two steps, with tag 2 followed by an untagged step; row 2 has
||| only its untagged step. Both observations are genuine lookup hits.
public export
0 l3r11CrossedOneTwoPrograms : (side : Bool) ->
  ( map (\fiber => (length (componentProgram (fiberComponent fiber)),
                  map registrationYieldTag (componentProgram (fiberComponent fiber))))
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach side)))) =
      Just (2, [Just 2, Nothing]),
    map (\fiber => (length (componentProgram (fiberComponent fiber)),
                  map registrationYieldTag (componentProgram (fiberComponent fiber))))
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 2 (registry (DPair.fst (l3r7FixtureReach side)))) =
      Just (1, [Nothing]))
l3r11CrossedOneTwoPrograms False = (Refl, Refl)
l3r11CrossedOneTwoPrograms True = (Refl, Refl)
