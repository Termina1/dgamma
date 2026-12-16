module DGamma.CP5L3R45ForwardStaticBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R45BirthsAtStaticCells
import DGamma.CP5L3R45ForwardStaticLookup
import DGamma.CP5L3R45StaticBirths
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the input's native mapped-generation arm and the static disposition
||| at its raw image. The witness is anchored to the literal left query cell.
public export
0 l3r45ForwardStaticBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor (leftFinalGenerations (generatedRegistrationTree inputs)) = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry endL) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  Not (VestigialEndpointGeneration name key world error value nameEq keyEq
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs)) actor endL) ->
  L3R41StaticDisposition inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) ->
  (peer : Fiber name key value world error **
    L3R45StaticBirths inputs actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) cell peer)
l3r45ForwardStaticBirths inputs alignedL alignedR actor stamp atSource cell found parent owned ordinary disposition =
  case leftCurrentGenerationMapped (endpointRenaming inputs) actor stamp atSource of
    Left inert => void (ordinary inert)
    Right (peerStamp ** (mapped, atPeer)) =>
      case l3r45ForwardStaticLookup inputs actor cell found ordinary disposition of
        (peer ** (peerFound, components, parents, bits)) => (peer **
          l3r45BirthsAtStaticCells inputs alignedL alignedR actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
            stamp peerStamp atSource atPeer mapped cell found peer peerFound
            parent (renameForward (currentNameBijection (endpointRenaming inputs)) parent) owned
            (peerParent (replace {p = \p => ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) p (fiberParent peer)} owned parents))
            components parents bits)
  where
    0 peerParent : {seen : Parent name} ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (ChildOf parent) seen ->
      seen = ChildOf (renameForward (currentNameBijection (endpointRenaming inputs)) parent)
    peerParent (ChildrenRelated exact) = cong ChildOf (sym exact)
