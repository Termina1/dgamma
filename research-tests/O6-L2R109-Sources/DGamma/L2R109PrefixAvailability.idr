module DGamma.L2R109PrefixAvailability

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Restrict a supplied availability trail to its actual physical prefix.
||| The retained boundary is the next source in that very trail.
export
prefixAvailability : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b, z : SystemState name key value world error} ->
  (front : Transitions a b) -> (0 tail : Transitions b z) ->
  DGamma.CP3.AvailabilityTrace name key world error value (appendTransitions front tail) ->
  DGamma.CP3.AvailabilityTrace name key world error value front
prefixAvailability NoTransitions _ (DGamma.CP3.AvailabilityEnd state) = DGamma.CP3.AvailabilityEnd state
prefixAvailability NoTransitions _ (DGamma.CP3.AvailabilityStep state _ _ _) = DGamma.CP3.AvailabilityEnd state
prefixAvailability (MoreTransitions _ rest) tail (DGamma.CP3.AvailabilityStep source edge _ later) =
  DGamma.CP3.AvailabilityStep source edge rest (prefixAvailability rest tail later)
