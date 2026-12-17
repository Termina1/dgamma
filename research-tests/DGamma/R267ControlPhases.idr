module DGamma.R267ControlPhases

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R246ControlBirthReadback
import DGamma.R247ControlPhase
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently checked Retire/Remove phases and actual pre-control
||| current scans on both sides. Being a Root is not inferred from a name.
public export
record R267ControlPhases
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target)
  {root : name} {action : Action name key value world error} (control : O19LocalControl root action)
  (hit : LocatedActionOccurrence action target) where
  constructor MkR267ControlPhases
  controlRowsAtCuts : R246ControlBirthReadback name key world error value nameEq
    (finiteDerivationOccurrenceCorrespondence chain) root hit
  0 sourceControlRoot : fiberParent (controlOldRow controlRowsAtCuts) = Root
  0 returnedControlRoot : fiberParent (controlNewRow controlRowsAtCuts) = Root
  0 sourceNativePhase : R247ControlPhase nameEq control
    (actionBeforeState (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
    (actionAfterState (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
    (transitionTag (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)))
    (controlOldRow controlRowsAtCuts)
  0 returnedNativePhase : R247ControlPhase nameEq control (actionBeforeState hit) (actionAfterState hit)
    (transitionTag (locatedTransition hit)) (controlNewRow controlRowsAtCuts)
  sourceCurrentStamp : RegistrationGeneration name
  returnedCurrentStamp : RegistrationGeneration name
  0 sourceControlCurrent : lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z []
    (beforeActionOccurrence (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)))) = Just sourceCurrentStamp
  0 returnedControlCurrent : lookupCurrentGeneration @{nameEq} root
    (scanFinalLive (scanGenerations nameEq Z [] (beforeActionOccurrence hit))) = Just returnedCurrentStamp
  0 controlStampForward : generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
    sourceCurrentStamp = returnedCurrentStamp
  0 controlStampBackward : generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
    returnedCurrentStamp = sourceCurrentStamp
