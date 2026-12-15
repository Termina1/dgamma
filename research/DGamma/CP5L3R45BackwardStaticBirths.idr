module DGamma.CP5L3R45BackwardStaticBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R45BackwardStaticLookup
import DGamma.CP5L3R45BirthsAtStaticCells
import DGamma.CP5L3R45StaticBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the exact native preimage and right inverse of the supplied history.
||| The resulting pair and parent relation stay oriented left-to-right.
public export
0 l3r45BackwardStaticBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (rightFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endR) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs)) actor endR) ->
  ((selected : name) -> L3R41StaticDisposition inputs selected
    (renameForward (currentNameBijection (endpointRenaming inputs)) selected)) ->
  (peer : Fiber name key value world error **
    L3R45StaticBirths inputs (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) actor peer cell)
l3r45BackwardStaticBirths inputs alignedL alignedR actor stamp atSource cell found parent owned ordinary allNames =
  case rightCurrentGenerationMapped (endpointRenaming inputs) actor stamp atSource of
    Left inert => void (ordinary inert)
    Right (peerStamp ** (mapped, atPeer)) =>
      case l3r45BackwardStaticLookup inputs actor cell found ordinary allNames of
        (peer ** (peerFound, components, parents, bits)) => (peer **
          l3r45BirthsAtStaticCells inputs alignedL alignedR (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) actor
            peerStamp stamp atPeer atSource
            (trans (cong (generationForward (generatedGenerationBijection inputs)) (sym mapped))
                   (generationRightInverse (generatedGenerationBijection inputs) stamp))
            peer peerFound cell found (renameBackward (currentNameBijection (endpointRenaming inputs)) parent) parent
            (peerParent (replace {p = \p => ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent peer) p} owned parents))
            owned components parents bits)
  where
    0 peerParent : {seen : Parent name} ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) seen (ChildOf parent) ->
      seen = ChildOf (renameBackward (currentNameBijection (endpointRenaming inputs)) parent)
    peerParent (ChildrenRelated exact) = cong ChildOf
      (trans (sym (renameLeftInverse (currentNameBijection (endpointRenaming inputs)) _))
        (cong (renameBackward (currentNameBijection (endpointRenaming inputs))) exact))
