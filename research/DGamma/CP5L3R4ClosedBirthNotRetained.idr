module DGamma.CP5L3R4ClosedBirthNotRetained

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At the exact original classified withdrawal birth, the retained-scanner
||| premise contradicts the actual later unload of its parent. This excludes
||| that retained evidence only; it is not a negation of FiberRelatedBy.
export
0 l3r4ClosedBirthNotRetained :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} -> {stamp : RegistrationGeneration name} ->
  (classified : DeletedGenerationClassification name key world error value nameEq trace stamp) ->
  NoParentUnload (deletedParent classified) (afterRegistration (deletedOccurrence classified)) -> Void
l3r4ClosedBirthNotRetained {name} {key} {world} {error} {value} classified retained =
  laterUnload retained (deletedParentEpisodeCloses classified)
  where
    0 laterUnload : {parent : name} ->
      {source, target : SystemState name key value world error} -> {tail : Transitions source target} ->
      NoParentUnload parent tail -> ActionOccurs (LUnload parent) tail -> Void
    laterUnload NoParentUnloadEnd occurrence impossible
    laterUnload (NoParentUnloadStep _ _ different safe) (ActionOccursHere _ _ unloaded) = different unloaded
    laterUnload (NoParentUnloadStep _ _ different safe) (ActionOccursLater _ _ later) = laterUnload safe later
