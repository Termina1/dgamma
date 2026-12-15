module DGamma.CP5L3R44AtOrdinaryEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37FinalNativeBirth
import DGamma.CP5L3R37PairedGenerationScans
import DGamma.CP5L3R41GeneratedStaticCriterion
import DGamma.CP5L3R41RequireGeneratedStatic
import DGamma.CP5L3R43FromLegacyCriterion
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the ordinary row relation at the same real birth pair before
||| applying R41 and R43. A bare endpoint is not a ConfluenceResult.
public export
0 l3r44AtOrdinaryEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq
    (currentNameBijection (endpointRenaming inputs)) endL endR ->
  {actorL, actorR, parentL, parentR : name} -> {component : Component key value world error} ->
  (bornL : LocatedGeneratedRegistration actorL parentL component tapeL) ->
  (bornR : LocatedGeneratedRegistration actorR parentR component tapeR) ->
  lookupCurrentGeneration @{nameEq} actorL (leftFinalGenerations (generatedRegistrationTree inputs)) = Just (registrationGeneration bornL) ->
  lookupCurrentGeneration @{nameEq} actorR (rightFinalGenerations (generatedRegistrationTree inputs)) = Just (registrationGeneration bornR) ->
  generationForward (generatedGenerationBijection inputs) (registrationGeneration bornL) = registrationGeneration bornR ->
  renameForward (currentNameBijection (endpointRenaming inputs)) actorL = actorR ->
  L3R43PortableStaticCriterion inputs actorL actorR
l3r44AtOrdinaryEndpoint {name} {key} {world} {error} {value} {nameEq} {endL} {endR}
    inputs alignedL alignedR endpoint {actorL} {actorR} bornL bornR liveL liveR image fixed =
  case l3r37PairedGenerationScans (generatedRegistrationTree inputs) of
    ((_ ** scanL), (_ ** scanR)) => case l3r37FinalNativeBirth scanL alignedL bornL liveL of
      (left ** (foundL, _, _)) => case l3r37FinalNativeBirth scanR alignedR bornR liveR of
        (right ** (foundR, _, _)) => l3r43FromLegacyCriterion inputs alignedL alignedR
          (l3r41RequireGeneratedStatic inputs alignedL alignedR bornL bornR liveL liveR image
            left foundL right foundR (present left right foundL foundR))
  where
    Raw : NameBijection name
    Raw = currentNameBijection (endpointRenaming inputs)

    Row : Type
    Row = Fiber name key value world error

    readLeft : Maybe Row
    readLeft = lookupFiber @{nameEq} actorL (registry endL)

    readRight : name -> Maybe Row
    readRight at = lookupFiber @{nameEq} at (registry endR)

    0 unpack : {cellL, cellR : Row} -> MaybeFiberRelatedBy Raw (Just cellL) (Just cellR) ->
      FiberRelatedBy Raw cellL cellR
    unpack (RenamedPresent related) = related

    0 present : (cellL, cellR : Row) -> readLeft = Just cellL -> readRight actorR = Just cellR ->
      FiberRelatedBy Raw cellL cellR
    present cellL cellR foundL foundR = unpack
      (replace {p = \seen => MaybeFiberRelatedBy Raw (Just cellL) seen} (trans (cong readRight fixed) foundR)
        (replace {p = \seen => MaybeFiberRelatedBy Raw seen (readRight (renameForward Raw actorL))}
          foundL (renamedControls endpoint actorL)))
