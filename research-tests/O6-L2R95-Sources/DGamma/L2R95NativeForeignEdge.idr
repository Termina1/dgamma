module DGamma.L2R95NativeForeignEdge

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R85CheckedForeignLookup
import DGamma.L2R95NativeLookupObservation

%default total
%unbound_implicits off

||| Lift the native frame of the exact Fired edge to the requested point
||| lookup on each endpoint. No presence premise and no evaluator rewrite.
export
0 nativeForeignEdge : (obs : DecEq Nat) -> (wanted : Nat) ->
  {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} -> (edge : Transition a b) ->
  (0 foreign : Not (wanted = actionOwner (transitionAction edge))) ->
  lookupFiber @{obs} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} wanted (registry b) = lookupFiber @{obs} wanted (registry a)
nativeForeignEdge obs wanted {a} {b} (Fired ne ke op tag checked) foreign =
  trans (nativeLookupObservation obs ne wanted b)
    (trans (checkedForeignLookup ne ke wanted op tag a b foreign checked) (nativeLookupObservation ne obs wanted a))
