module DGamma.R256RosterRejectionDetail

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R227EmptyRootSyntax
import DGamma.R253BodyOccurrence
import DGamma.R256LegacyObstruction
import DGamma.R256ObstructionUnmarked
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift the obstructing body occurrence to the authoritative source tape
||| and identify the exact R227 flag of that same selected member.
public export
0 r256RosterRejectionDetail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {order : List name} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq order source) ->
  (actor : name) -> (member : Elem actor order) ->
  (blocked : R256LegacyObstruction (blockBody (decomposedBlock blocks actor member))) ->
  (legacyEmptyWrapperSyntax (blockActorOnly (decomposedBlock blocks actor member)) = False,
   LocatedActionOccurrence (blockedAction blocked) source)
r256RosterRejectionDetail blocks actor member blocked =
  (r256ObstructionUnmarked (blockActorOnly (decomposedBlock blocks actor member)) blocked,
   r253BodyOccurrence (decomposedBlock blocks actor member) (blockedOccurrence blocked))
