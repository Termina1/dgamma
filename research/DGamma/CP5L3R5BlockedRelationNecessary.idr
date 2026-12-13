module DGamma.CP5L3R5BlockedRelationNecessary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R4ChildExcludesVestigial
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| In this exact cell, the ordinary alternative is necessary. The two
||| lookups exclude unilateral absence; the actual child excludes a pair
||| of vestigial certificates. No registry or name map is changed.
export
0 l3r5BlockedRelationNecessary :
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
  EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor ->
  FiberRelatedBy (expectedBridgeBijection inputs) (blockedLeftFiber cell) (blockedRightFiber cell)
l3r5BlockedRelationNecessary {nameEq} {keyEq} {inputs} {actor} cell (MkEndpointFiberRelatedModuloVestigial disposition) =
  case disposition of
    Left regular => case replace
      {p = \rows => MaybeFiberRelatedBy (expectedBridgeBijection inputs) (fst rows) (snd rows)}
      (cong2 (,) (blockedLeftLookup cell) (blockedRightLookup cell)) regular of
        RenamedPresent relation => relation
    Right (Left (_, rightMissing)) => case trans (sym rightMissing) (blockedRightLookup cell) of Refl impossible
    Right (Right (Left (leftMissing, _))) => case trans (sym leftMissing) (blockedLeftLookup cell) of Refl impossible
    Right (Right (Right (vestigialLeft, vestigialRight))) =>
      case blockedChild cell of
        Left (child ** fiber ** (found, owned)) =>
          void (l3r4ChildExcludesVestigial nameEq keyEq actor child fiber found owned vestigialLeft)
        Right (child ** fiber ** (found, owned)) =>
          void (l3r4ChildExcludesVestigial nameEq keyEq (renameForward (expectedBridgeBijection inputs) actor)
            child fiber found owned vestigialRight)
