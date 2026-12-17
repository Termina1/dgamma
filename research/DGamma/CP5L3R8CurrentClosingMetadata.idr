module DGamma.CP5L3R8CurrentClosingMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R7SamePhysicalBirthMetadata
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back an earlier classification as the metadata of the exact native
||| parent generation. Only same-side physical birth identity is used.
export
0 l3r8CurrentClosingMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  {actor : name} -> {stamp : RegistrationGeneration name} ->
  (native : CurrentGenerationBirth name key world error value tape actor stamp) ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  (currentBirthParent native, currentBirthComponent native) = (ChildOf (deletedParent closed), deletedComponent closed)
l3r8CurrentClosingMetadata nameEq tape native
  (MkDeletedGenerationClassification parent component
    (MkLocatedGeneratedRegistration before afterState prefixTape step tailTape actionExact split) exact closes) =
  snd (l3r7SamePhysicalBirthMetadata tape (currentLocatedBirth native)
    (MkLocatedActionOccurrence before afterState prefixTape step tailTape actionExact split)
    (trans (sym (currentBirthStampExact native)) (sym exact)))
