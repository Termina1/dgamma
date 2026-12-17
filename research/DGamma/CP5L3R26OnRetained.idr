module DGamma.CP5L3R26OnRetained

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23LiveResolution
import Decidable.Equality

%default total
%unbound_implicits off

||| Demand an additional fact only on the returned retained payload,
||| without rewriting the existing classifier or its other branches.
public export
0 L3R26OnRetained :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {peerResult : RegistrationEvent name key world error value -> Type} ->
  {child : name} -> {stamp : RegistrationGeneration name} ->
  ((event : RegistrationEvent name key world error value) -> peerResult event -> Type) ->
  L3R23LiveResolution nameEq whole events peerResult child stamp -> Type
L3R26OnRetained obligation (L3R23LiveRoot _ _) = ()
L3R26OnRetained obligation (L3R23LiveClosing _ _ _) = ()
L3R26OnRetained obligation (L3R23LiveRetained _ event _ _ _ _ _ _ payload) = obligation event payload
