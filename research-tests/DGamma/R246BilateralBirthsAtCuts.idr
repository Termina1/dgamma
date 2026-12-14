module DGamma.R246BilateralBirthsAtCuts

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246CutBirthOccurrence
import DGamma.R246FiniteBirthForward
import Decidable.Equality

%default total
%unbound_implicits off

||| Read one birth from each of two observed row lookups at genuine cuts.
||| The target birth's real origin and source uniqueness certify the same
||| immutable parent/component and both directions of generation readback.
||| The lookups are evidence, not premises asserting their agreement.
public export
0 r246BilateralBirthsAtCuts :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq target ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  {a, b : Action name key value world error} ->
  (original : LocatedActionOccurrence a source) -> (reached : LocatedActionOccurrence b target) ->
  (selected : name) -> (old, new : Fiber name key value world error) ->
  lookupFiber @{nameEq} selected (registry (actionBeforeState original)) = Just old ->
  lookupFiber @{nameEq} selected (registry (actionBeforeState reached)) = Just new ->
  (oldBirth : LocatedActionOccurrence (OInsert selected (fiberParent old) (fiberComponent old)) source **
   newBirth : LocatedActionOccurrence (OInsert selected (fiberParent new) (fiberComponent new)) target **
   ((fiberParent old, fiberComponent old) = (fiberParent new, fiberComponent new),
    generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
      (locatedRegistrationGeneration oldBirth) = locatedRegistrationGeneration newBirth,
    generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
      (locatedRegistrationGeneration newBirth) = locatedRegistrationGeneration oldBirth))
r246BilateralBirthsAtCuts {name} {key} {world} {error} {value} protocol nameEq keyEq {source} {target}
    chain sourceBundle targetBundle unique original reached selected old new oldFound newFound =
  connect (r246CutBirthOccurrence protocol nameEq keyEq sourceBundle original selected old oldFound)
    (r246CutBirthOccurrence protocol nameEq keyEq targetBundle reached selected new newFound)
  where
    0 connect :
      (oldHit : LocatedActionOccurrence (OInsert selected (fiberParent old) (fiberComponent old)) source) ->
      (newHit : LocatedActionOccurrence (OInsert selected (fiberParent new) (fiberComponent new)) target) ->
      (oldBirth : LocatedActionOccurrence (OInsert selected (fiberParent old) (fiberComponent old)) source **
       newBirth : LocatedActionOccurrence (OInsert selected (fiberParent new) (fiberComponent new)) target **
       ((fiberParent old, fiberComponent old) = (fiberParent new, fiberComponent new),
        generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
          (locatedRegistrationGeneration oldBirth) = locatedRegistrationGeneration newBirth,
        generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
          (locatedRegistrationGeneration newBirth) = locatedRegistrationGeneration oldBirth))
    connect oldHit newHit =
      certify (trans (cong (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)))
          (cong (MkRegistrationGeneration selected)
            (uniqueInsertionPosition unique selected (fiberParent old) (fiberParent new) (fiberComponent old) (fiberComponent new)
               oldHit (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) newHit))))
        (r246FiniteBirthForward chain (fiberParent new) newHit))
      where
        0 certify : generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
            (locatedRegistrationGeneration oldHit) = locatedRegistrationGeneration newHit ->
          (oldBirth : LocatedActionOccurrence (OInsert selected (fiberParent old) (fiberComponent old)) source **
           newBirth : LocatedActionOccurrence (OInsert selected (fiberParent new) (fiberComponent new)) target **
           ((fiberParent old, fiberComponent old) = (fiberParent new, fiberComponent new),
            generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
              (locatedRegistrationGeneration oldBirth) = locatedRegistrationGeneration newBirth,
            generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
              (locatedRegistrationGeneration newBirth) = locatedRegistrationGeneration oldBirth))
        certify forward = (oldHit ** newHit **
          (uniqueRawBirthMetadata name key world error value nameEq keyEq source unique selected
            (fiberParent old) (fiberParent new) (fiberComponent old) (fiberComponent new)
            oldHit (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) newHit),
           forward, trans (cong (generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))) (sym forward))
             (generationLeftInverse (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)) (locatedRegistrationGeneration oldHit))))
