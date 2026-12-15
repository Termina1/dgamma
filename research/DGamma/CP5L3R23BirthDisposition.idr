module DGamma.CP5L3R23BirthDisposition

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23ClosingCut
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Classification at one physical generated insertion. The retained arm
||| owns membership in this scanner's word; the closing arm does not ask
||| for a peer and carries the original closure certificate instead.
public export
data L3R23BirthDisposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) ->
  List (RegistrationEvent name key world error value) ->
  (child, parent : name) -> Component key value world error -> Nat -> Type where
  L3R23RetainedAtBirth :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {initial, finalState : SystemState name key value world error} ->
    {whole : Transitions initial finalState} ->
    {events : List (RegistrationEvent name key world error value)} ->
    {child, parent : name} -> {component : Component key value world error} -> {site : Nat} ->
    (event : RegistrationEvent name key world error value) ->
    (0 member : Elem event events) ->
    L3R22RetainedCut nameEq whole event ->
    (0 sameChild : eventChild event = child) ->
    (0 sameParent : eventParent event = parent) ->
    (0 sameComponent : eventComponent event = component) ->
    (0 sameStamp : eventChildGeneration event = MkRegistrationGeneration child site) ->
    L3R23BirthDisposition nameEq whole events child parent component site
  L3R23DiscardedAtBirth :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} ->
    {initial, finalState : SystemState name key value world error} ->
    {whole : Transitions initial finalState} ->
    {events : List (RegistrationEvent name key world error value)} ->
    {child, parent : name} -> {component : Component key value world error} -> {site : Nat} ->
    L3R23ClosingCut nameEq whole child parent component site ->
    L3R23BirthDisposition nameEq whole events child parent component site
