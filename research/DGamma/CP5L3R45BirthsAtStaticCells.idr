module DGamma.CP5L3R45BirthsAtStaticCells

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37PairedGenerationScans
import DGamma.CP5L3R40BirthOfQueriedCell
import DGamma.CP5L3R45StaticBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the two physical insertions at the stated current stamps in the
||| input's own scans. Transport the right birth over the literal observed
||| component equality, preserving its stamp.
public export
0 l3r45BirthsAtStaticCells :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actorL, actorR : name) -> (stampL, stampR : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actorL (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stampL ->
  lookupCurrentGeneration @{nameEq} actorR (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stampR ->
  generationForward (generatedGenerationBijection inputs) stampL = stampR ->
  (cellL : Fiber name key value world error) -> lookupFiber @{nameEq} actorL (registry endL) = Just cellL ->
  (cellR : Fiber name key value world error) -> lookupFiber @{nameEq} actorR (registry endR) = Just cellR ->
  (parentL, parentR : name) -> fiberParent cellL = ChildOf parentL -> fiberParent cellR = ChildOf parentR ->
  fiberComponent cellL = fiberComponent cellR ->
  ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent cellL) (fiberParent cellR) ->
  retired cellL = retired cellR -> L3R45StaticBirths inputs actorL actorR cellL cellR
l3r45BirthsAtStaticCells inputs alignedL alignedR actorL actorR stampL stampR currentL currentR image
    cellL foundL cellR foundR parentL parentR ownsL ownsR component parents bits =
  case l3r37PairedGenerationScans (generatedRegistrationTree inputs) of
    ((_ ** scanL), (_ ** scanR)) =>
      case l3r40BirthOfQueriedCell scanL alignedL actorL stampL currentL cellL foundL parentL ownsL of
        (birthL ** exactL) =>
          case replace {p = \comp => (birth : LocatedGeneratedRegistration actorR parentR comp tapeR **
            stampR = registrationGeneration birth)} (sym component)
            (l3r40BirthOfQueriedCell scanR alignedR actorR stampR currentR cellR foundR parentR ownsR) of
              (birthR ** exactR) => MkL3R45StaticBirths foundL foundR parentL parentR ownsL ownsR parents bits
                birthL birthR (trans currentL (cong Just exactL)) (trans currentR (cong Just exactR))
                (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym exactL)) (trans image exactR))
