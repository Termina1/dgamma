module DGamma.CP5L3R7FixtureReach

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

||| Both exact action words execute from the empty registry. There is no
||| oracle or Maybe at this boundary: the two successful observations are
||| converted to the actual indexed native transition evidence.
public export
l3r7FixtureReach : (order : Bool) ->
  (end : SystemState Nat Void (const Unit) Unit Void **
    tape : Transitions (MkSystemState () emptyContext) end **
    L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (l3r7FixtureWord order) tape)
l3r7FixtureReach order = side order
  where
    obtain : {a : Type} -> (observed : Maybe a) -> (0 success : isJust observed = True) -> a
    obtain (Just value) _ = value
    obtain Nothing Refl impossible

    side : (selected : Bool) ->
      (end : SystemState Nat Void (const Unit) Unit Void **
        tape : Transitions (MkSystemState () emptyContext) end **
        L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (l3r7FixtureWord selected) tape)
    side False = obtain (l3r7ExecuteWord
      (the (DecEq Nat) %search) (the (DecEq Void) %search) (MkSystemState () emptyContext)
      (l3r7FixtureWord False)) Refl
    side True = obtain (l3r7ExecuteWord
      (the (DecEq Nat) %search) (the (DecEq Void) %search) (MkSystemState () emptyContext)
      (l3r7FixtureWord True)) Refl
