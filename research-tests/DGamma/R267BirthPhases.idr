module DGamma.R267BirthPhases

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R264RegistrationRow
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Insert readbacks and freshly current stamps at both post-birth
||| cuts of one mapped root. These do not assert attachment or placement.
public export
record R267BirthPhases
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target)
  {root : name} {component : Component key value world error}
  (hit : LocatedActionOccurrence (OInsert root Root component) target) where
  constructor MkR267BirthPhases
  0 originalBirthRow : R264RegistrationRow nameEq keyEq root Root component
    (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
  0 reachedBirthRow : R264RegistrationRow nameEq keyEq root Root component (locatedTransition hit)
  0 reachedBirthGuard : provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error}
    (componentProvisions component) (bindings (registry (actionBeforeState hit))) = True
  0 originalBirthCurrent : lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z []
    (appendTransitions (beforeActionOccurrence (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
      (MoreTransitions (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)) NoTransitions)))) =
    Just (locatedRegistrationGeneration (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
  0 reachedBirthCurrent : lookupCurrentGeneration @{nameEq} root (scanFinalLive (scanGenerations nameEq Z []
    (appendTransitions (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) NoTransitions)))) =
    Just (locatedRegistrationGeneration hit)
  0 birthStampForward : generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
    (locatedRegistrationGeneration (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)) = locatedRegistrationGeneration hit
  0 birthStampBackward : generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
    (locatedRegistrationGeneration hit) = locatedRegistrationGeneration (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)
