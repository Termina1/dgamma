module DGamma.CP5L3R46ClauseAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R46OrdinaryClause
import DGamma.CP5L3R46VestigialClause
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift every static disposition at the exact raw pair to a clause equation.
||| Every absent or vestigial alternative is false on both sides. A supplied
||| ordinary branch is handled as ordinary even if it admits an inert row.
public export
0 l3r46ClauseAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ((actor : name) -> L3R41StaticDisposition inputs actor
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (candidate : name -> Bool) -> SupportSolution {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate endL ->
  (actor : name) ->
  supportClause @{nameEq} @{keyEq} candidate actor endL =
  supportClause @{nameEq} @{keyEq} (\at => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) at))
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR
l3r46ClauseAgreement inputs allNames candidate solution actor = case staticDisposition (allNames actor) of
  Left (left ** right ** (readL, readR, component, parents, bits)) =>
    l3r46OrdinaryClause inputs allNames candidate solution actor left right readL readR component parents bits
  Right (Left (absentL, absentR)) => rewrite absentL in rewrite absentR in Refl
  Right (Right (Left (inertL, absentR))) => rewrite absentR in fromLeft inertL
  Right (Right (Right (Left (absentL, inertR)))) => rewrite absentL in sym (fromRight inertR)
  Right (Right (Right (Right (inertL, inertR)))) => trans (fromLeft inertL) (sym (fromRight inertR))
  where
    0 fromLeft : VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL ->
      supportClause @{nameEq} @{keyEq} candidate actor endL = False
    fromLeft = l3r46VestigialClause nameEq keyEq candidate endL actor

    0 fromRight : VestigialEndpointGeneration name key world error value nameEq keyEq
      (rightFinalGenerations (generatedRegistrationTree inputs))
      (rightDeletedGenerations (generatedRegistrationTree inputs))
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR ->
      supportClause @{nameEq} @{keyEq} (\at => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) at))
        (renameForward (currentNameBijection (endpointRenaming inputs)) actor) endR = False
    fromRight = l3r46VestigialClause nameEq keyEq
      (\at => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) at)) endR
      (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
