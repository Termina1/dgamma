module DGamma.L2R94InspectLiteralTrailHead

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R94LiteralTrailHead

%default total
%unbound_implicits off

||| Destructure a single paired layer, using the native tape as the witness
||| for the AvailabilityStep's erased duplicate tail index.
export
inspectLiteralTrailHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (0 result : {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
    (0 trail : DGamma.CP3.AvailabilityTrace name key world error value tape) -> Type) ->
  LiteralTrailHead result -> {0 a, z : SystemState name key value world error} -> (tape : Transitions a z) ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value tape) -> result trail
inspectLiteralTrailHead result handler NoTransitions (DGamma.CP3.AvailabilityEnd state) = onEmptyTrail handler state
inspectLiteralTrailHead result handler (MoreTransitions edge rest) (DGamma.CP3.AvailabilityStep source _ _ later) =
  onTrailStep handler source edge rest later
