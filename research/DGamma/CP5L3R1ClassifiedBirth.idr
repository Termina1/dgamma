module DGamma.CP5L3R1ClassifiedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O21EndpointIdentitySpike
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the ordinal of the actual classified generated O-Insert in the
||| original tape. Its retained stamp links the ordinary occurrence to the
||| exact withdrawn generation; no arbitrary birth of that name is chosen.
export
0 l3r1ClassifiedInsertOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  {generation : RegistrationGeneration name} ->
  (classified : DeletedGenerationClassification name key world error value nameEq original generation) ->
  (birth : LocatedActionOccurrence (OInsert (generationName generation) (ChildOf (deletedParent classified))
    (deletedComponent classified)) original ** locatedRegistrationGeneration birth = generation)
l3r1ClassifiedInsertOccurrence
  (MkDeletedGenerationClassification parent component
    (MkLocatedGeneratedRegistration before afterState earlier edge suffix action decomposition) stamp closes) =
  (MkLocatedActionOccurrence before afterState earlier edge suffix action decomposition ** stamp)
