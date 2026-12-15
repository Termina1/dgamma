module DGamma.CP5L3R41EndpointRootBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5RootOrchestrationTransportSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A present root at the original endpoint has its own actual root
||| insertion with the same literal component, not a generated birth.
public export
0 l3r41EndpointRootBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} ->
  (tape : Transitions initial end) -> AlignedTransitions name key world error value nameEq keyEq tape ->
  bindings (registry initial) = [] ->
  (actor : name) -> (cell : Fiber name key value world error) ->
  lookupFiber @{nameEq} actor (registry end) = Just cell -> fiberParent cell = Root ->
  RootActionOccurs name key world error value nameEq (OInsert actor Root (fiberComponent cell)) tape
l3r41EndpointRootBirth {name} {key} {world} {error} {value} {nameEq} {keyEq} tape aligned empty actor cell found root =
  build (replace {p = \parent => LocatedActionOccurrence (OInsert actor parent (fiberComponent cell)) tape} root
    (rawMetadataBirthAtPrefix name key world error value nameEq keyEq tape tape NoTransitions
      (currentBirthTraceAppendEmpty name key world error value tape) aligned empty actor cell found))
  where
    0 build : (birth : LocatedActionOccurrence (OInsert actor Root (fiberComponent cell)) tape) ->
      RootActionOccurs name key world error value nameEq (OInsert actor Root (fiberComponent cell)) tape
    build birth = rootActionFromLocated name key world error value nameEq tape (OInsert actor Root (fiberComponent cell))
      birth (RootInsertStep (locatedAction birth))
