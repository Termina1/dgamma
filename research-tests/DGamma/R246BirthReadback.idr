module DGamma.R246BirthReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246FiniteBirthForward
import Decidable.Equality

%default total
%unbound_implicits off

||| Relate independently observed source and reached births, not arbitrary
||| raw generation stamps. Global source uniqueness identifies the selected
||| original occurrence's stamp with the sealed origin. The inverse then
||| reads it back through the very same map.
public export
0 r246BirthReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (child : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (original : LocatedActionOccurrence (OInsert child parent component) source) ->
  (reached : LocatedActionOccurrence (OInsert child parent component) target) ->
  (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
      (locatedRegistrationGeneration original) = locatedRegistrationGeneration reached,
   generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
      (locatedRegistrationGeneration reached) = locatedRegistrationGeneration original)
r246BirthReadback chain unique child parent component original reached =
  conclude (trans (cong (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)))
      (cong (MkRegistrationGeneration child) (uniqueInsertionPosition unique child parent parent component component original
        (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) reached))))
    (r246FiniteBirthForward chain parent reached))
  where
    0 conclude : generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
        (locatedRegistrationGeneration original) = locatedRegistrationGeneration reached ->
      (generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
          (locatedRegistrationGeneration original) = locatedRegistrationGeneration reached,
       generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
          (locatedRegistrationGeneration reached) = locatedRegistrationGeneration original)
    conclude forward = (forward, trans
      (cong (generationBackward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))) (sym forward))
      (generationLeftInverse (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
        (locatedRegistrationGeneration original)))
