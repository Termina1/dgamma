module DGamma.CP5L3R41BackwardBirthNecessity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R27OrdinaryStaticFields
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37PairedGenerationScans
import DGamma.CP5L3R40BirthOfQueriedCell
import DGamma.CP5L3R41ReadReturnedBackward
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The backward R37 birth demand is necessary, including literal component
||| payload. The input's current map supplies the peer stamp; the returned
||| ordinary endpoint supplies the actual cell, its component and parent.
||| No birth, control, canonical-placement, or orchestration premise is read.
public export
0 l3r41BackwardBirthNecessity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R37ExactBirthDemand nameEq keyEq tapeR tapeL
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (rightDeletedGenerations (generatedRegistrationTree inputs))
    (renameBackward (currentNameBijection (endpointRenaming inputs)))
l3r41BackwardBirthNecessity {name} {key} {world} {error} {value} {nameEq} {tapeL} {tapeR}
    inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case rightCurrentGenerationMapped (endpointRenaming inputs) actor stamp atSource of
    Left vestigial => void (ordinary vestigial)
    Right (peerStamp ** (_, atPeer)) =>
      case l3r41ReadReturnedBackward inputs result actor cell found ordinary of
        (peer ** (peerFound, related)) => case l3r27OrdinaryStaticFields related of
          (componentExact, parentRelated) =>
            case l3r37PairedGenerationScans (generatedRegistrationTree inputs) of
              ((_ ** scanL), (_ ** scanR)) =>
                case l3r40BirthOfQueriedCell scanR alignedR actor stamp atSource cell found parent owned of
                  (birthR ** stampR) =>
                    case l3r40BirthOfQueriedCell scanL alignedL
                      (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
                      peerStamp atPeer peer peerFound (renameBackward (currentNameBijection (endpointRenaming inputs)) parent)
                      (peerParent (replace {p = \p => ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (fiberParent peer) p}
                        owned parentRelated)) of
                        (birthL ** stampL) => pack (fiberComponent cell) (fiberComponent peer) (sym componentExact)
                          birthR stampR birthL stampL atPeer
  where
    0 peerParent : {observed : Parent name} ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) observed (ChildOf parent) ->
      observed = ChildOf (renameBackward (currentNameBijection (endpointRenaming inputs)) parent)
    peerParent (ChildrenRelated exact) = cong ChildOf
      (trans (sym (renameLeftInverse (currentNameBijection (endpointRenaming inputs)) _))
        (cong (renameBackward (currentNameBijection (endpointRenaming inputs))) exact))

    0 pack : (componentR, componentL : Component key value world error) -> componentR = componentL ->
      (birthR : LocatedGeneratedRegistration actor parent componentR tapeR) -> stamp = registrationGeneration birthR ->
      (birthL : LocatedGeneratedRegistration (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
        (renameBackward (currentNameBijection (endpointRenaming inputs)) parent) componentL tapeL) ->
      {peerStamp : RegistrationGeneration name} -> peerStamp = registrationGeneration birthL ->
      lookupCurrentGeneration @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
        (leftFinalGenerations (generatedRegistrationTree inputs)) = Just peerStamp ->
      L3R37ExactBirthPair nameEq tapeR tapeL (leftFinalGenerations (generatedRegistrationTree inputs))
        actor (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) stamp
    pack componentR _ Refl birthR stampR birthL stampL atPeer = MkL3R37ExactBirthPair componentR parent
      (renameBackward (currentNameBijection (endpointRenaming inputs)) parent) birthR birthL stampR
      (trans atPeer (cong Just stampL))
