module DGamma.CP5L3R41RootMetadataFromBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5RootOrchestrationTransportSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual peer root insertion determines the immutable fields at a
||| present query, using the original global freshness hypothesis.
public export
0 l3r41RootMetadataFromBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} ->
  (tape : Transitions initial end) -> AlignedTransitions name key world error value nameEq keyEq tape ->
  bindings (registry initial) = [] -> UniqueRawNameInsertions name key world error value nameEq keyEq tape ->
  (actor : name) -> (component : Component key value world error) ->
  RootActionOccurs name key world error value nameEq (OInsert actor Root component) tape ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry end) = Just cell ->
  (fiberParent cell = Root, fiberComponent cell = component)
l3r41RootMetadataFromBirth {name} {key} {world} {error} {value} {nameEq} {keyEq}
    tape aligned empty unique actor component rootBirth cell found =
  case uniqueRawBirthMetadata name key world error value nameEq keyEq tape unique actor (fiberParent cell) Root
    (fiberComponent cell) component
    (rawMetadataBirthAtPrefix name key world error value nameEq keyEq tape tape NoTransitions
      (currentBirthTraceAppendEmpty name key world error value tape) aligned empty actor cell found)
    (rootActionLocated name key world error value nameEq tape (OInsert actor Root component) rootBirth) of
      same => (cong fst same, cong snd same)
