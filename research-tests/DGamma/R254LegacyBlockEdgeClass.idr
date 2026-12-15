module DGamma.R254LegacyBlockEdgeClass

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R254LegacyEdgeClass
import DGamma.R254OwnedOrYielded
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic opening belongs to the selected owner. Every later edge
||| is classified by its membership in the inspected restricted body.
public export
0 r254LegacyBlockEdgeClass :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, before, afterState : SystemState name key value world error} -> {tape : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor tape) ->
  LegacyActorOnly actor (blockBody block) ->
  (step : Transition before afterState) -> OccursIn step (actorBlockTrace block) ->
  R254OwnedOrYielded actor (transitionAction step)
r254LegacyBlockEdgeClass block legacy _ OccursHere = Left (Refl, Refl)
r254LegacyBlockEdgeClass block legacy step (OccursLater hit) = r254LegacyEdgeClass legacy step hit
