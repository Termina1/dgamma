module DGamma.L2R109SuffixRequest

import DGamma.Calculus

%default total
%unbound_implicits off

||| Native grammar for an actual original post-Root request. Neither
||| constructor proposes an edge on a second tape.
public export
data SuffixRequest : {name, key, world, error : Type} -> {0 value : key -> Type} ->
  Action name key value world error -> RuleTag -> Type where
  SuffixRoot : {name, key, world, error : Type} -> {0 value : key -> Type} ->
    (actor : name) -> (component : Component key value world error) ->
    SuffixRequest (OInsert actor Root component) OInsertTag
  SuffixRetire : {name, key, world, error : Type} -> {0 value : key -> Type} ->
    (actor : name) -> SuffixRequest {key} {world} {error} {value} (ORetire actor) ORetireTag
