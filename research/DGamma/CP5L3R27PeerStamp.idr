module DGamma.CP5L3R27PeerStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ClosingRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence about the actual raw peer. The exception arm already owns
||| its closing stamp. The unchanged arm uses the original historical
||| map and must still classify the returned current stamp.
public export
data L3R27PeerStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (live : GenerationEnvironment name) ->
  (deleted : List (RegistrationGeneration name)) ->
  (end : SystemState name key value world error) ->
  (chosenPeer, fixedPeer : name) -> RegistrationGeneration name -> Type where
  L3R27ScopeClosing :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
    {live : GenerationEnvironment name} -> {deleted : List (RegistrationGeneration name)} ->
    {end : SystemState name key value world error} -> {chosenPeer, fixedPeer : name} ->
    {mapped : RegistrationGeneration name} ->
    L3R18ClosingRow nameEq live deleted end chosenPeer ->
    L3R27PeerStamp nameEq live deleted end chosenPeer fixedPeer mapped
  L3R27ScopeMapped :
    {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
    {live : GenerationEnvironment name} -> {deleted : List (RegistrationGeneration name)} ->
    {end : SystemState name key value world error} -> {chosenPeer, fixedPeer : name} ->
    {mapped : RegistrationGeneration name} ->
    (0 unchanged : chosenPeer = fixedPeer) ->
    (peerStamp : RegistrationGeneration name) ->
    (0 exactHistory : mapped = peerStamp) ->
    (0 current : lookupCurrentGeneration @{nameEq} chosenPeer live = Just peerStamp) ->
    L3R27PeerStamp nameEq live deleted end chosenPeer fixedPeer mapped
