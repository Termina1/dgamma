module DGamma.CP5L3R8ScannedClosingClassification

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Repackage a closing arm at its exact scanner-stamped original birth.
||| The close stays on the suffix of that very insertion.
export
0 l3r8ScannedClosingClassification :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} ->
  (event : RegistrationEvent name key world error value) ->
  (birth : ScannedRegistrationBirth name key world error value Z tape event) ->
  DeletedClosingRegistration event (afterActionOccurrence (scannedLocatedBirth birth)) ->
  DeletedGenerationClassification name key world error value nameEq tape (eventChildGeneration event)
l3r8ScannedClosingClassification {name} {key} {world} {error} {value} nameEq {tape} event
  (MkScannedRegistrationBirth
    (MkLocatedActionOccurrence before afterState prefixTape step tailTape actionExact split) exact) closed =
  replace {p = DeletedGenerationClassification name key world error value nameEq tape} (sym exact)
    (MkDeletedGenerationClassification (eventParent event) (eventComponent event)
      (MkLocatedGeneratedRegistration before afterState prefixTape step tailTape actionExact split)
      Refl (deletedParentEpisodeCloses closed))
