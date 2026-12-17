module DGamma.CP5L3R16CrossedProgramLength

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R16CrossedInactiveReadback
import DGamma.CP5L3R16ExpectedInactive
import DGamma.CP5L3R16InactiveControlView
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Project the exact row observation to program length, preserving absence.
public export
0 l3r16CrossedProgramLength : (side : Bool) -> (actor : Nat) ->
  map (\fiber => length (componentProgram (fiberComponent fiber)))
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r7FixtureReach side)))) =
  map (\shape => length (componentProgram (fst shape))) (l3r16ExpectedInactive actor)
l3r16CrossedProgramLength side actor = trans
  (eraseOtherFields (lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r7FixtureReach side)))))
  (cong (map (\shape => length (componentProgram (fst shape)))) (l3r16CrossedInactiveReadback side actor))
  where
    0 eraseOtherFields : (row : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      map (\fiber => length (componentProgram (fiberComponent fiber))) row =
      map (\shape => length (componentProgram (fst shape))) (l3r16InactiveControlView row)
    eraseOtherFields Nothing = Refl
    eraseOtherFields (Just fiber) = Refl
