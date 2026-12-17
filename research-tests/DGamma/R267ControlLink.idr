module DGamma.R267ControlLink

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R267ControlPhases
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| At both native pre-control cuts the scanned current generation is
||| the stamp of this particular transported birth. Chronology on one
||| tape does not assert equality with the birth's other-tape ordinal.
public export
record R267ControlLink
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target}
  {root : name} {action : Action name key value world error} {control : O19LocalControl root action}
  {hit : LocatedActionOccurrence action target} (phases : R267ControlPhases chain control hit)
  {component : Component key value world error}
  (birth : LocatedActionOccurrence (OInsert root Root component) target) where
  constructor MkR267ControlLink
  0 sourceControlUsesBirth : lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z []
    (beforeActionOccurrence (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)))) =
    Just (locatedRegistrationGeneration (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) birth))
  0 returnedControlUsesBirth : lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z []
    (beforeActionOccurrence hit))) = Just (locatedRegistrationGeneration birth)
  0 sourceBirthBeforeControl : LT
    (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) birth))
    (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
  0 returnedBirthBeforeControl : LT (locatedActionOrdinal birth) (locatedActionOrdinal hit)
  0 sourceControlStampIsBirth : sourceCurrentStamp phases =
    locatedRegistrationGeneration (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) birth)
  0 returnedControlStampIsBirth : returnedCurrentStamp phases = locatedRegistrationGeneration birth
