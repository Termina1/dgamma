module DGamma.CP5L3R56PathTrack

import DGamma.Calculus
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R56ForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| During an installation, keep the already-reached path to the exact
||| pre-Begin cut and the genuine physical episode accrued since. A close
||| can resume waiting only by extending that path with recovery replay.
public export
data L3R56PathTrack :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {initial, finalState, cursor, bound : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> (rest : Transitions cursor bound) -> Type where
  L3R56Waiting :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
    {initial, finalState, cursor, bound : SystemState name key value world error} ->
    {whole : Transitions initial finalState} -> {rest : Transitions cursor bound} ->
    (0 inactive : installedAt @{nameEq} actor cursor = False) ->
    (0 path : L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} initial) (projectEffectState @{nameEq} cursor)) ->
    L3R56PathTrack nameEq keyEq actor whole rest
  L3R56InEpisode :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
    {initial, finalState, pre, cursor, bound : SystemState name key value world error} ->
    {whole : Transitions initial finalState} -> {rest : Transitions cursor bound} ->
    (0 episode : EpisodePrefix name key world error value nameEq keyEq actor pre cursor) ->
    (0 live : installedAt @{nameEq} actor cursor = True) ->
    (0 path : L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} initial) (projectEffectState @{nameEq} pre)) ->
    (0 embedded : OccurrenceEmbedding (appendTransitions (inside episode) rest) whole) ->
    L3R56PathTrack nameEq keyEq actor whole rest
