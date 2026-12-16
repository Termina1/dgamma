module DGamma.L2R94LiteralTrailHead

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Consuming one-layer view. Both handlers return a result indexed by the
||| input trail itself; a step exposes the original runtime edge and tail.
public export
record LiteralTrailHead {name, key, world, error : Type} {value : key -> Type}
    (0 result : {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
      (0 trail : DGamma.CP3.AvailabilityTrace name key world error value tape) -> Type) where
  constructor MkLiteralTrailHead
  onEmptyTrail : (at : SystemState name key value world error) -> result (DGamma.CP3.AvailabilityEnd at)
  onTrailStep : {0 b, z : SystemState name key value world error} ->
    (a : SystemState name key value world error) -> (edge : Transition a b) -> (rest : Transitions b z) ->
    (later : DGamma.CP3.AvailabilityTrace name key world error value rest) ->
    result (DGamma.CP3.AvailabilityStep a edge rest later)
