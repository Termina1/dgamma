module DGamma.CP5L3R24RefineRetainedResolution

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23LiveResolution
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Refine only the retained branch of a literal live-origin query. Root
||| and closing-born provenance do not request peer evidence at all.
public export
0 l3r24RefineRetainedResolution :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {fromPeer, toPeer : RegistrationEvent name key world error value -> Type} ->
  {child : name} -> {stamp : RegistrationGeneration name} ->
  ((event : RegistrationEvent name key world error value) ->
    eventChildGeneration event = stamp -> fromPeer event -> toPeer event) ->
  L3R23LiveResolution nameEq whole events fromPeer child stamp ->
  L3R23LiveResolution nameEq whole events toPeer child stamp
l3r24RefineRetainedResolution upgrade (L3R23LiveRoot origin external) = L3R23LiveRoot origin external
l3r24RefineRetainedResolution upgrade (L3R23LiveClosing origin generated closing) =
  L3R23LiveClosing origin generated closing
l3r24RefineRetainedResolution upgrade (L3R23LiveRetained origin event member cut sameChild sameParent sameComponent stamped peer) =
  L3R23LiveRetained origin event member cut sameChild sameParent sameComponent stamped (upgrade event stamped peer)
