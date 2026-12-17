module DGamma.CP5L3R5BlockedUnsupported

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R1InertEndpoint
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5WithdrawnOriginalStatus
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The supported-original O20 bridge is unavailable on either precise row.
||| This does not imply absence or rule out an ordinary control relation.
export
0 l3r5BlockedUnsupported :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  (cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} actor leftFinal = False,
    isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
      (renameForward (expectedBridgeBijection inputs) actor) rightFinal = False)
l3r5BlockedUnsupported {name} {key} {world} {error} {value} {nameEq} {keyEq}
  {leftFinal} {rightFinal} {inputs} {leftCapital} {rightCapital} {actor} cell =
  (l3r1WithdrawnFiberUnsupported name key world error value nameEq keyEq leftFinal actor
    (blockedLeftFiber cell) (blockedLeftLookup cell) (fst (l3r5WithdrawnOriginalStatus nameEq keyEq
      leftCapital actor (blockedLeftWithdrawn cell) (blockedLeftFiber cell) (blockedLeftLookup cell))),
   l3r1WithdrawnFiberUnsupported name key world error value nameEq keyEq rightFinal
    (renameForward (expectedBridgeBijection inputs) actor) (blockedRightFiber cell) (blockedRightLookup cell)
    (fst (l3r5WithdrawnOriginalStatus nameEq keyEq rightCapital
      (renameForward (expectedBridgeBijection inputs) actor) (blockedRightWithdrawn cell)
      (blockedRightFiber cell) (blockedRightLookup cell))))
