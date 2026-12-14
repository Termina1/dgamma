module DGamma.R246FiniteBirthForward

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R246FiniteRootForward
import Decidable.Equality

%default total
%unbound_implicits off

||| Root births use the native root seal; attached child births use the
||| generated registration seal with its all-action coherence equation.
||| Both compare genuine stamps in the two different tapes.
public export
0 r246FiniteBirthForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {child : name} -> (parent : Parent name) -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert child parent component) target) ->
  generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
    (locatedRegistrationGeneration (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) birth)) =
  locatedRegistrationGeneration birth
r246FiniteBirthForward chain Root birth = r246FiniteRootForward chain birth
r246FiniteBirthForward chain (ChildOf _) (MkLocatedActionOccurrence before afterState front step tail action split) =
  atBirth (MkLocatedGeneratedRegistration before afterState front step tail action split)
  where
    0 atBirth : {child, parent : name} -> {component : Component key value world error} ->
      (observed : LocatedGeneratedRegistration child parent component target) ->
      generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
        (locatedRegistrationGeneration (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain)
          (generatedRegistrationActionOccurrence observed))) = registrationGeneration observed
    atBirth observed = o19PhysicalGeneratedStamp chain observed
      (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain)
        (generatedRegistrationActionOccurrence observed))) Refl
