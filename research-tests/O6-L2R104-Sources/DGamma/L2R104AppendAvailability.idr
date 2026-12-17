module DGamma.L2R104AppendAvailability

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Join two production witnesses without evaluating any edge.
export
appendAvailability : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b, z : SystemState name key value world error} ->
  (front : Transitions a b) -> (0 tail : Transitions b z) ->
  DGamma.CP3.AvailabilityTrace name key world error value front ->
  DGamma.CP3.AvailabilityTrace name key world error value tail ->
  DGamma.CP3.AvailabilityTrace name key world error value (appendTransitions front tail)
appendAvailability NoTransitions tail (DGamma.CP3.AvailabilityEnd _) later = later
appendAvailability (MoreTransitions _ rest) tail (DGamma.CP3.AvailabilityStep source edge _ front) later =
  DGamma.CP3.AvailabilityStep source edge (appendTransitions rest tail) (appendAvailability rest tail front later)
