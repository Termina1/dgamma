module DGamma.CP5L3R9ClosedBirthAuthentication

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the scanner-selected closed birth itself as the authentication.
export
0 l3r9ClosedBirthAuthentication :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} -> {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  CurrentGenerationBirth name key world error value tape (generationName stamp) stamp
l3r9ClosedBirthAuthentication closed =
  authenticate (deletedOccurrence closed) (deletedOccurrenceGeneration closed)
  where
    0 authenticate :
      (birth : LocatedGeneratedRegistration (generationName stamp) (deletedParent closed) (deletedComponent closed) tape) ->
      registrationGeneration birth = stamp ->
      CurrentGenerationBirth name key world error value tape (generationName stamp) stamp
    authenticate (MkLocatedGeneratedRegistration before afterState prior step rest action split) exact =
      MkCurrentGenerationBirth (ChildOf (deletedParent closed)) (deletedComponent closed)
        (MkLocatedActionOccurrence before afterState prior step rest action split) (sym exact)
