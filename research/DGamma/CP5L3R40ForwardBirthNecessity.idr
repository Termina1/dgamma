module DGamma.CP5L3R40ForwardBirthNecessity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R27OrdinaryStaticFields
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37PairedGenerationScans
import DGamma.CP5L3R40BirthOfQueriedCell
import DGamma.CP5L3R40ReadReturnedOrdinary
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The forward R37 birth demand is necessary, including literal component
||| payload. The input's current map supplies the peer stamp; the returned
||| ordinary endpoint supplies the actual cell, its component and parent.
||| No birth, control, canonical-placement, or orchestration premise is read.
public export
0 l3r40ForwardBirthNecessity :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ConfluenceResult name key world error value protocol nameEq keyEq tapeL tapeR
    (generatedGenerationBijection inputs) (currentNameBijection (endpointRenaming inputs)) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  L3R37ExactBirthDemand nameEq keyEq tapeL tapeR
    (leftFinalGenerations (generatedRegistrationTree inputs))
    (rightFinalGenerations (generatedRegistrationTree inputs))
    (leftDeletedGenerations (generatedRegistrationTree inputs))
    (renameForward (currentNameBijection (endpointRenaming inputs)))
l3r40ForwardBirthNecessity {name} {key} {world} {error} {value} {nameEq} {tapeL} {tapeR}
    inputs result alignedL alignedR actor stamp atSource cell found parent owned ordinary =
  case leftCurrentGenerationMapped (endpointRenaming inputs) actor stamp atSource of
    Left vestigial => void (ordinary vestigial)
    Right (peerStamp ** (_, atPeer)) =>
      case l3r40ReadReturnedOrdinary inputs result actor cell found ordinary of
        (peer ** (peerFound, related)) => case l3r27OrdinaryStaticFields related of
          (componentExact, parentRelated) =>
            case l3r37PairedGenerationScans (generatedRegistrationTree inputs) of
              ((_ ** scanL), (_ ** scanR)) =>
                case l3r40BirthOfQueriedCell scanL alignedL actor stamp atSource cell found parent owned of
                  (birthL ** stampL) =>
                    case l3r40BirthOfQueriedCell scanR alignedR
                      (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
                      peerStamp atPeer peer peerFound (renameForward (currentNameBijection (endpointRenaming inputs)) parent)
                      (peerParent (replace {p = \p => ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) p (fiberParent peer)}
                        owned parentRelated)) of
                        (birthR ** stampR) => pack (fiberComponent cell) (fiberComponent peer) componentExact
                          birthL stampL birthR stampR atPeer
  where
    0 peerParent : {observed : Parent name} ->
      ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) (ChildOf parent) observed ->
      observed = ChildOf (renameForward (currentNameBijection (endpointRenaming inputs)) parent)
    peerParent (ChildrenRelated exact) = cong ChildOf (sym exact)

    0 pack : (componentL, componentR : Component key value world error) -> componentL = componentR ->
      (birthL : LocatedGeneratedRegistration actor parent componentL tapeL) -> stamp = registrationGeneration birthL ->
      (birthR : LocatedGeneratedRegistration (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (renameForward (currentNameBijection (endpointRenaming inputs)) parent) componentR tapeR) ->
      {peerStamp : RegistrationGeneration name} -> peerStamp = registrationGeneration birthR ->
      lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
        (rightFinalGenerations (generatedRegistrationTree inputs)) = Just peerStamp ->
      L3R37ExactBirthPair nameEq tapeL tapeR (rightFinalGenerations (generatedRegistrationTree inputs))
        actor (renameForward (currentNameBijection (endpointRenaming inputs)) actor) stamp
    pack componentL _ Refl birthL stampL birthR stampR atPeer = MkL3R37ExactBirthPair componentL parent
      (renameForward (currentNameBijection (endpointRenaming inputs)) parent) birthL birthR stampL
      (trans atPeer (cong Just stampR))
