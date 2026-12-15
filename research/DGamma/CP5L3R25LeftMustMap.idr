module DGamma.CP5L3R25LeftMustMap

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R25RejectVestigial
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the right current stamp from CP3's original endpoint field after
||| ruling out the vestigial alternative at this exact left generation.
public export
0 l3r25LeftMustMap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping left right registrations) ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations registrations) = Just stamp ->
  Not (Elem stamp (leftDeletedGenerations registrations)) ->
  (peer : RegistrationGeneration name **
    (generationForward mapping stamp = peer,
     lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection endpoint) actor)
       (rightFinalGenerations registrations) = Just peer))
l3r25LeftMustMap endpoint actor stamp found retained =
  case leftCurrentGenerationMapped endpoint actor stamp found of
    Left vestigial => void (l3r25RejectVestigial found retained vestigial)
    Right mapped => mapped
