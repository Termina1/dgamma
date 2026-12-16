module DGamma.L2R104SpliceAvailability

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Share the existing runtime prefix states and transition edges, and
||| replace the trail only after the actual common cut.
export
spliceAvailability : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, b, oldEnd, newEnd : SystemState name key value world error} ->
  (front : Transitions a b) -> (0 oldTail : Transitions b oldEnd) -> (0 newTail : Transitions b newEnd) ->
  DGamma.CP3.AvailabilityTrace name key world error value (appendTransitions front oldTail) ->
  DGamma.CP3.AvailabilityTrace name key world error value newTail ->
  DGamma.CP3.AvailabilityTrace name key world error value (appendTransitions front newTail)
spliceAvailability NoTransitions oldTail newTail original later = later
spliceAvailability (MoreTransitions _ rest) oldTail newTail (DGamma.CP3.AvailabilityStep source edge _ original) later =
  DGamma.CP3.AvailabilityStep source edge (appendTransitions rest newTail)
    (spliceAvailability rest oldTail newTail original later)
