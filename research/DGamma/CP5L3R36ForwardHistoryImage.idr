module DGamma.CP5L3R36ForwardHistoryImage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Historical forward image at the *supplied* current map. Discarded birth
||| membership is not required to be false: only full source vestigiality
||| must be impossible, and the peer must have its own lookup at this image.
public export
0 l3r36ForwardHistoryImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {mapping : RegistrationGenerationBijection name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq mapping tapeL tapeR} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping tapeL tapeR tree) ->
  (actor : name) -> (source, peer : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations tree) = Just source ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations tree) (leftDeletedGenerations tree) actor endL) ->
  lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection endpoint) actor)
    (rightFinalGenerations tree) = Just peer ->
  generationForward mapping source = peer
l3r36ForwardHistoryImage endpoint actor source peer atSource nonVestigial atPeer =
  case leftCurrentGenerationMapped endpoint actor source atSource of
    Left vestigial => void (nonVestigial vestigial)
    Right (_ ** (image, found)) => trans image (justInjective (trans (sym found) atPeer))
