module DGamma.L2R76ResidentDecisionFrame

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R76NatRegistryDecisionCoherence

%default total
%unbound_implicits off

||| Convert only a point lookup on the actual registry, never the whole
||| evaluator dictionary or a proof field of a native transition.
export
0 residentDecisionFrame : (l, r : DecEq Nat) -> (actor : Nat) -> (row : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (state : SystemState Nat Bool (\_ => Unit) Unit String) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{l} actor (registry state) =
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{r} actor (registry state)
residentDecisionFrame l r actor row (MkSystemState _ (MkCoeffectContext entries _)) =
  fst (natRegistryDecisionCoherence l r actor row entries)
