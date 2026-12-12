module DGamma.CP5L3R1CurrentWithdrawal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceRenamingCompositionSpike
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| With actual left presence and mapped right absence, an accepted mapped
||| current birth would force right presence. The only remaining alternative
||| is the accepted scanner's complete original left vestigial packet.
export
0 l3r1PresentLeftAtMissingRight :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (bindings (registry initial) = []) ->
  (selected : name) -> (observed : Fiber name key value world error) ->
  lookupFiber {name = name} {key = key} {value = value} {world = world}
    {error = error} @{nameEq} selected (registry leftFinal) = Just observed ->
  lookupFiber {name = name} {key = key} {value = value} {world = world}
    {error = error} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) selected)
      (registry rightFinal) = Nothing ->
  VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree sameInputs))
    (leftDeletedGenerations (generatedRegistrationTree sameInputs)) selected leftFinal
l3r1PresentLeftAtMissingRight name key world error value nameEq keyEq left right
  sameInputs leftAligned rightAligned empty selected observed found missing =
    case acceptedLeftEndpointCurrent name key world error value nameEq keyEq left right
      (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
      leftAligned empty selected observed found of
      (generation ** current) =>
        case leftCurrentGenerationMapped (endpointRenaming sameInputs) selected generation current of
          Left packet => packet
          Right (opposite ** (_, oppositeCurrent)) =>
            case acceptedRightCurrentFiber name key world error value nameEq keyEq left right
              (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
              rightAligned (renameForward (expectedBridgeBijection sameInputs) selected)
              opposite oppositeCurrent of
              (_ ** oppositeFound) => void (nothingIsNotJust (trans (sym missing) oppositeFound))
