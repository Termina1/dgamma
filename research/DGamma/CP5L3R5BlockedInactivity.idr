module DGamma.CP5L3R5BlockedInactivity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R5WithdrawnOriginalStatus
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Recover the ordinary CP3 retirement index and both clean lifecycle
||| observations on precisely the stored original fibers, not the survivors.
export
0 l3r5BlockedInactivity :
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
  (retired (blockedLeftFiber cell) = retired (blockedRightFiber cell),
    fiberLifecycle (blockedLeftFiber cell) = Inactive Nothing,
    fiberLifecycle (blockedRightFiber cell) = Inactive Nothing,
    bindings (ownedValues (fiberTable (blockedLeftFiber cell))) = [],
    bindings (ownedValues (fiberTable (blockedRightFiber cell))) = [])
l3r5BlockedInactivity {nameEq} {keyEq} {inputs} {leftCapital} {rightCapital} {actor} cell =
  case l3r5WithdrawnOriginalStatus nameEq keyEq leftCapital actor
    (blockedLeftWithdrawn cell) (blockedLeftFiber cell) (blockedLeftLookup cell) of
    (leftRetired, leftClean, leftEmpty) =>
      case l3r5WithdrawnOriginalStatus nameEq keyEq rightCapital
        (renameForward (expectedBridgeBijection inputs) actor)
        (blockedRightWithdrawn cell) (blockedRightFiber cell) (blockedRightLookup cell) of
        (rightRetired, rightClean, rightEmpty) =>
          (trans leftRetired (sym rightRetired), leftClean, rightClean, leftEmpty, rightEmpty)
