module DGamma.CP5L3R28RightReach

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Independently check the entire 21-edge right word from empty. Its
||| action index keeps the literal original True word and the two removals.
public export
l3r28RightReach :
  (end : SystemState Nat Void (const Unit) Unit Void **
    tape : Transitions (MkSystemState () emptyContext) end **
    L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (l3r7FixtureWord True ++ [ORemove 3, ORemove 1]) tape)
l3r28RightReach = accept (l3r7ExecuteWord
  (the (DecEq Nat) %search) (the (DecEq Void) %search) (MkSystemState () emptyContext)
  (l3r7FixtureWord True ++ [ORemove 3, ORemove 1])) Refl
  where
    accept : {a : Type} -> (observed : Maybe a) -> (0 success : isJust observed = True) -> a
    accept (Just actual) _ = actual
    accept Nothing Refl impossible
