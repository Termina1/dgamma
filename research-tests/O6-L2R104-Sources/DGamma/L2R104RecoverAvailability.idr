module DGamma.L2R104RecoverAvailability

import Data.DPair
import Data.Singleton
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R104ObserveCheckedTarget

%default total
%unbound_implicits off

||| Reuse both retained endpoints. Observe the evaluator only on edges
||| whose target is an unretained interior state, and keep the original
||| Fired edges as the indices of the production witness.
export
recoverAvailability : {name, key, world, error : Type} -> {value : key -> Type} ->
  (start, end : SystemState name key value world error) -> (run : Transitions start end) ->
  DGamma.CP3.AvailabilityTrace name key world error value run
recoverAvailability start end run = go run (Val start) (Val end)
  where
    go : {0 a, z : SystemState name key value world error} -> (tape : Transitions a z) ->
      Singleton a -> Singleton z -> DGamma.CP3.AvailabilityTrace name key world error value tape
    go NoTransitions (Val source) _ = DGamma.CP3.AvailabilityEnd source
    go (MoreTransitions edge NoTransitions) (Val source) (Val target) =
      DGamma.CP3.AvailabilityStep source edge NoTransitions (DGamma.CP3.AvailabilityEnd target)
    go (MoreTransitions edge (MoreTransitions next tail)) (Val source) target =
      case observeCheckedTarget source edge of
        Element actual exact => DGamma.CP3.AvailabilityStep source edge (MoreTransitions next tail)
          (go (MoreTransitions next tail) (reindex exact (Val actual)) target)
