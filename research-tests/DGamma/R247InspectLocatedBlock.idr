module DGamma.R247InspectLocatedBlock

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247InspectInstalled
import DGamma.R247InspectOutsideLifecycle
import Decidable.Equality

%default total
%unbound_implicits off

||| Validate the full open episode at its independently identified opening
||| and native body cut. An owned word alone does not establish a block:
||| check installation, exterior lifecycle exclusion and final activity.
public export
0 r247InspectLocatedBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {initial, pre, opened, cut, end : SystemState name key value world error} ->
  {whole : Transitions initial end} ->
  (earlier : Transitions initial pre) -> (opening : BeginStep nameEq keyEq owner pre opened) ->
  (body : Transitions opened cut) -> (later : Transitions cut end) ->
  appendTransitions earlier (MoreTransitions (beginTransition opening) (appendTransitions body later)) = whole ->
  AlignedTransitions name key world error value nameEq keyEq body ->
  ActorLifecycleOnly nameEq owner body ->
  Maybe (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner whole)
r247InspectLocatedBlock nameEq keyEq owner {end} earlier opening body later exact aligned grammar =
  case r247InspectOutsideLifecycle nameEq owner earlier of
    Nothing => Nothing
    Just beforeLife => case r247InspectOutsideLifecycle nameEq owner later of
      Nothing => Nothing
      Just afterLife => case r247InspectInstalled nameEq keyEq owner body aligned of
        Nothing => Nothing
        Just installed => case decEq (supportedActiveAt @{nameEq} owner end) True of
          No _ => Nothing
          Yes active => Just (MkLocatedOpenEpisodeBlock _ _ _ earlier opening body installed grammar later
            beforeLife afterLife active exact)
