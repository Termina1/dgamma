module DGamma.CP5L3R25RightMustMap

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25RejectVestigial
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the left current stamp using the original backward endpoint field.
public export
0 l3r25RightMustMap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping left right registrations) ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations registrations) = Just stamp ->
  Not (Elem stamp (rightDeletedGenerations registrations)) ->
  (peer : RegistrationGeneration name **
    (generationBackward mapping stamp = peer,
     lookupCurrentGeneration @{nameEq} (renameBackward (currentNameBijection endpoint) actor)
       (leftFinalGenerations registrations) = Just peer))
l3r25RightMustMap endpoint actor stamp found retained =
  case rightCurrentGenerationMapped endpoint actor stamp found of
    Left vestigial => void (l3r25RejectVestigial found retained vestigial)
    Right mapped => mapped
