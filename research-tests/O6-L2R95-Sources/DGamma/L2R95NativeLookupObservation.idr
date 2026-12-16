module DGamma.L2R95NativeLookupObservation

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R76ResidentDecisionFrame

%default total
%unbound_implicits off

||| Pointwise Nat lookup agreement includes Nothing. The nonempty case
||| instantiates R76 with an actual head row, not a demanded resident at wanted.
export
0 nativeLookupObservation : (left, right : DecEq Nat) -> (wanted : Nat) ->
  (state : SystemState Nat Bool (\_ => Unit) Unit String) ->
  lookupFiber @{left} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} wanted (registry state) =
  lookupFiber @{right} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} wanted (registry state)
nativeLookupObservation left right wanted (MkSystemState ambient (MkCoeffectContext [] evidence)) = Refl
nativeLookupObservation left right wanted (MkSystemState ambient (MkCoeffectContext (Bind owner row :: rest) evidence)) =
  residentDecisionFrame left right wanted row (MkSystemState ambient (MkCoeffectContext (Bind owner row :: rest) evidence))
