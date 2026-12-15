module DGamma.R256InspectDecomposition

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R256InspectBlockRoster
import DGamma.R256LegacyObstruction
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Use only the source decomposition's own observer and exact order.
public export
0 r256InspectDecomposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {order : List name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq order source) ->
  Either (actor : name ** member : Elem actor order ** R256LegacyObstruction (blockBody (decomposedBlock blocks actor member)))
    ((actor : name) -> (member : Elem actor order) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member)))
r256InspectDecomposition {order} blocks = r256InspectBlockRoster order (decomposedBlock blocks)
