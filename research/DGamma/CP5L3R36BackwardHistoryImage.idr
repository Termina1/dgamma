module DGamma.CP5L3R36BackwardHistoryImage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Historical backward image at the supplied raw preimage, independently
||| of whether the source or peer birth is in the discarded history.
public export
0 l3r36BackwardHistoryImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {mapping : RegistrationGenerationBijection name} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {tree : RegistrationCorrespondenceByGeneration nameEq mapping tapeL tapeR} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping tapeL tapeR tree) ->
  (actor : name) -> (source, peer : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations tree) = Just source ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations tree) (rightDeletedGenerations tree) actor endR) ->
  lookupCurrentGeneration @{nameEq} (renameBackward (currentNameBijection endpoint) actor)
    (leftFinalGenerations tree) = Just peer ->
  generationBackward mapping source = peer
l3r36BackwardHistoryImage endpoint actor source peer atSource nonVestigial atPeer =
  case rightCurrentGenerationMapped endpoint actor source atSource of
    Left vestigial => void (nonVestigial vestigial)
    Right (_ ** (image, found)) => trans image (justInjective (trans (sym found) atPeer))
