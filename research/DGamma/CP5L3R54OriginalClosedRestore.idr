module DGamma.CP5L3R54OriginalClosedRestore

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R54BeginOwnEntries
import DGamma.CP5L3R54ClosedOwnEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original independent tape, the complete checked episode restores
||| exactly the actor's pre-Begin entries. The embedding includes the Unload.
public export
0 l3r54OriginalClosedRestore :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, pre, afterState : SystemState name key value world error} ->
  {tape : Transitions first last} ->
  (episode : ClosedEpisode name key world error value nameEq keyEq actor pre afterState) ->
  OccurrenceEmbedding (closedTransitions episode) tape ->
  TraceIndependent name key world error value keyEq tape ->
  bindings (effectTables (projectEffectState @{nameEq} pre) actor) =
  bindings (effectTables (projectEffectState @{nameEq} afterState) actor)
l3r54OriginalClosedRestore nameEq keyEq actor episode embedded independent =
  trans (l3r54BeginOwnEntries nameEq keyEq actor (closedOpening episode))
    (l3r54ClosedOwnEntries nameEq keyEq actor episode (traceIndependentUnderEmbedding embedded independent))
