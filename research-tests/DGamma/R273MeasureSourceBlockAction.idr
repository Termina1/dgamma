module DGamma.R273MeasureSourceBlockAction

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19WholeRootObstructionSpike

%default total
%unbound_implicits off

||| Read the operational local slot against the particular occurrence's
||| global origin. No converse is inferred from equal action values.
public export
0 r273MeasureSourceBlockAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  (position : Nat) -> (inside : LT position (actorBlockTransitionCount block)) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request tape) ->
  transitionCount (traceBeforeBlock block) + position = locatedActionOrdinal hit ->
  atAction (o19SelectBlockOrdinal block position inside) = request
r273MeasureSourceBlockAction {tape} block position inside hit exact =
  o19SameOrdinalAction tape (atLocation (o19SelectBlockOrdinal block position inside)) hit
    (trans (atOrdinal (o19SelectBlockOrdinal block position inside)) exact)
