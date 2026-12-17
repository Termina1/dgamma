module DGamma.CP5L3R45OrdinaryQuietEquivalence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R45ClosedLife
import DGamma.CP5L3R45ClosedLifeAtLookup
import DGamma.CP5L3R45OrdinaryQuietGap
import DGamma.CP5L3R45QuietLifeNecessary
import DGamma.CP5L3R45QuietLifeSuffices
import Decidable.Equality

%default total
%unbound_implicits off

||| On the two actual paired quiet/nonfailed endpoints, after choosing an
||| ordinary static row at the supplied map, the missing CP3 control field
||| is exactly the quiet lifecycle gap. This neither chooses an ordinary
||| rather than vestigial arm nor adds tables/ambient/schedule comparisons.
public export
0 l3r45OrdinaryQuietEquivalence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  quiet @{nameEq} @{keyEq} endL = True -> noFailedFibers endL = True ->
  quiet @{nameEq} @{keyEq} endR = True -> noFailedFibers endR = True ->
  (actor : name) ->
  (cellL : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cellL ->
  (cellR : Fiber name key value world error) ->
  lookupFiber @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (registry endR) = Just cellR ->
  (sameComponent : fiberComponent cellL = fiberComponent cellR) ->
  ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent cellL) (fiberParent cellR) ->
  retired cellL = retired cellR ->
  ( L3R45OrdinaryQuietGap nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR cellL cellR sameComponent ->
      FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) cellL cellR,
    FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) cellL cellR ->
      L3R45OrdinaryQuietGap nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR cellL cellR sameComponent )
l3r45OrdinaryQuietEquivalence {nameEq} {keyEq} {endL} {endR} inputs quietL nonfailedL quietR nonfailedR actor
    cellL@(MkFiber component parentL bitL tableL lifeL) foundL cellR@(MkFiber _ parentR bitR tableR lifeR) foundR Refl parents bits =
  ( \fields => RenamedFibers parentL parentR bitL bitR tableL tableR lifeL lifeR parents bits
      (l3r45QuietLifeSuffices observedL observedR fields),
    \related => l3r45QuietLifeNecessary observedL observedR (readLife related) )
  where
    0 observedL : L3R45ClosedLife lifeL (targetFiber @{nameEq} @{keyEq} cellL (registry endL))
    observedL = l3r45ClosedLifeAtLookup nameEq keyEq endL quietL nonfailedL actor cellL foundL

    0 observedR : L3R45ClosedLife lifeR (targetFiber @{nameEq} @{keyEq} cellR (registry endR))
    observedR = l3r45ClosedLifeAtLookup nameEq keyEq endR quietR nonfailedR
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) cellR foundR

    0 readLife : FiberRelatedBy (currentNameBijection (endpointRenaming inputs)) cellL cellR ->
      LifecycleRelatedBy (currentNameBijection (endpointRenaming inputs)) lifeL lifeR
    readLife (RenamedFibers _ _ _ _ _ _ _ _ _ _ lifecycle) = lifecycle
