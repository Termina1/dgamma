module DGamma.CP5L3R18ResidentBirthDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18MatchedResidentBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| One direction of the necessary upstream producer for a fixed raw map.
||| Demand it for every current non-vestigial child, including a child whose
||| exact stamp is in discardedL. It is not a predicate on the survivor queue.
public export
L3R18ResidentBirthDemand :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  RegistrationProtocol Void (const Unit) Unit Void ->
  L3R15Cursor nameEq keyEq opsL endL -> L3R15Cursor nameEq keyEq opsR endR ->
  GenerationEnvironment Nat -> GenerationEnvironment Nat ->
  List (RegistrationGeneration Nat) -> (Nat -> Nat) -> Type
L3R18ResidentBirthDemand {nameEq} {keyEq} {endL} protocol left right liveL liveR discardedL image =
  (actor, site, parent : Nat) ->
  (cell : Fiber Nat Void (const Unit) Unit Void) ->
  (0 current : lookupCurrentGeneration @{nameEq} actor liveL = Just (MkRegistrationGeneration actor site)) ->
  (0 present : lookupFiber @{nameEq} actor (registry endL) = Just cell) ->
  (0 child : fiberParent cell = ChildOf parent) ->
  (0 ordinary : Not (VestigialEndpointGeneration Nat Void Unit Void (const Unit)
    nameEq keyEq liveL discardedL actor endL)) ->
  L3R18MatchedResidentBirth protocol left right liveL liveR actor (image actor) site
