module DGamma.CP5L3R54SeedTrack

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryModelTrace
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| While absent/inactive, the projected table is empty. While installed,
||| keep the empty pre-Begin read, real open episode and an embedding of
||| its installed prefix followed by the unconsumed physical suffix.
public export
data L3R54SeedTrack :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, cursor : SystemState name key value world error} ->
  (whole : Transitions first last) -> (rest : Transitions cursor last) -> Type where
  L3R54Waiting :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
    {first, last, cursor : SystemState name key value world error} ->
    {whole : Transitions first last} -> {rest : Transitions cursor last} ->
    (0 inactive : installedAt @{nameEq} actor cursor = False) ->
    (0 empty : bindings (effectTables (projectEffectState @{nameEq} cursor) actor) = []) ->
    L3R54SeedTrack nameEq keyEq actor whole rest
  L3R54InEpisode :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
    {first, last, pre, cursor : SystemState name key value world error} ->
    {whole : Transitions first last} -> {rest : Transitions cursor last} ->
    (0 episode : EpisodePrefix name key world error value nameEq keyEq actor pre cursor) ->
    (0 live : installedAt @{nameEq} actor cursor = True) ->
    (0 empty : bindings (effectTables (projectEffectState @{nameEq} pre) actor) = []) ->
    (0 embedded : OccurrenceEmbedding (appendTransitions (inside episode) rest) whole) ->
    L3R54SeedTrack nameEq keyEq actor whole rest
