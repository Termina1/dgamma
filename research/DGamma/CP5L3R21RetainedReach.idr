module DGamma.CP5L3R21RetainedReach

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Construct both exact checked executions from the same empty state.
public export
l3r21RetainedReach : (side : Bool) ->
  (end : SystemState Nat Void (const Unit) Unit Void **
    tape : Transitions (MkSystemState () emptyContext) end **
    L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (l3r21RetainedWord side) tape)
l3r21RetainedReach side = obtain side
  where
    fromObservation : {a : Type} -> (observed : Maybe a) -> (0 success : isJust observed = True) -> a
    fromObservation (Just value) _ = value
    fromObservation Nothing Refl impossible

    obtain : (order : Bool) ->
      (end : SystemState Nat Void (const Unit) Unit Void **
        tape : Transitions (MkSystemState () emptyContext) end **
        L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) (l3r21RetainedWord order) tape)
    obtain False = fromObservation (l3r7ExecuteWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (MkSystemState () emptyContext) (l3r21RetainedWord False)) Refl
    obtain True = fromObservation (l3r7ExecuteWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (MkSystemState () emptyContext) (l3r21RetainedWord True)) Refl
