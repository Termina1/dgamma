module DGamma.CP5L3R23LiveResolution

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23ClosingCut
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Results for a final generation. Only a genuinely retained scanner
||| member can carry a peer result; a closing-born resident has independent
||| local provenance and an external birth is outside the generated match.
public export
data L3R23LiveResolution :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) ->
  (events : List (RegistrationEvent name key world error value)) ->
  (peerResult : RegistrationEvent name key world error value -> Type) ->
  (child : name) -> RegistrationGeneration name -> Type where
  L3R23LiveRoot :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {initial, finalState : SystemState name key value world error} ->
    {whole : Transitions initial finalState} ->
    {events : List (RegistrationEvent name key world error value)} ->
    {peerResult : RegistrationEvent name key world error value -> Type} ->
    {child : name} -> {stamp : RegistrationGeneration name} ->
    (origin : CurrentGenerationBirth name key world error value whole child stamp) ->
    (0 external : currentBirthParent origin = Root) ->
    L3R23LiveResolution nameEq whole events peerResult child stamp
  L3R23LiveClosing :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {initial, finalState : SystemState name key value world error} ->
    {whole : Transitions initial finalState} ->
    {events : List (RegistrationEvent name key world error value)} ->
    {peerResult : RegistrationEvent name key world error value -> Type} ->
    {child, parent : name} -> {stamp : RegistrationGeneration name} ->
    (origin : CurrentGenerationBirth name key world error value whole child stamp) ->
    (0 generated : currentBirthParent origin = ChildOf parent) ->
    L3R23ClosingCut nameEq whole child parent (currentBirthComponent origin) (generationBirthOrdinal stamp) ->
    L3R23LiveResolution nameEq whole events peerResult child stamp
  L3R23LiveRetained :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {initial, finalState : SystemState name key value world error} ->
    {whole : Transitions initial finalState} ->
    {events : List (RegistrationEvent name key world error value)} ->
    {peerResult : RegistrationEvent name key world error value -> Type} ->
    {child : name} -> {stamp : RegistrationGeneration name} ->
    (origin : CurrentGenerationBirth name key world error value whole child stamp) ->
    (event : RegistrationEvent name key world error value) ->
    (0 member : Elem event events) -> L3R22RetainedCut nameEq whole event ->
    (0 sameChild : eventChild event = child) ->
    (0 sameParent : ChildOf (eventParent event) = currentBirthParent origin) ->
    (0 sameComponent : eventComponent event = currentBirthComponent origin) ->
    (0 exactStamp : eventChildGeneration event = stamp) ->
    peerResult event -> L3R23LiveResolution nameEq whole events peerResult child stamp
