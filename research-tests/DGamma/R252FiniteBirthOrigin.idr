module DGamma.R252FiniteBirthOrigin

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R246TypedForwardReadback
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow any authentic generated birth through the actual finite path.
||| The registration-specific origin reads back the original coordinate,
||| and the *same* finite replay bijection maps its generation to the
||| reached one. Neither is guessed from a nominal actor name.
public export
0 r252FiniteBirthOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (original : LocatedGeneratedRegistration child parent component source) ->
  (reached : LocatedGeneratedRegistration child parent component target **
    (registrationOrdinal (replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence chain) reached) = registrationOrdinal original,
     generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)) (registrationGeneration original) =
       registrationGeneration reached))
r252FiniteBirthOrigin {target} chain {child} {parent} {component} original =
  case r246TypedForwardReadback chain (generatedRegistrationActionOccurrence original) of
    (hit ** (ordinal, _, _)) => convert hit ordinal
  where
    0 seal : (reached : LocatedGeneratedRegistration child parent component target) ->
      registrationOrdinal (replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence chain) reached) = registrationOrdinal original ->
      (picked : LocatedGeneratedRegistration child parent component target **
        (registrationOrdinal (replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence chain) picked) = registrationOrdinal original,
         generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)) (registrationGeneration original) =
           registrationGeneration picked))
    seal reached back = (reached ** (back,
      trans (cong (\n => generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
        (MkRegistrationGeneration child n)) (sym back))
        (replayGeneratedOrdinalPreserved (finiteDerivationOccurrenceCorrespondence chain) reached)))

    0 attach : (reached : LocatedGeneratedRegistration child parent component target) ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain)
        (generatedRegistrationActionOccurrence reached)) = registrationOrdinal original ->
      (picked : LocatedGeneratedRegistration child parent component target **
        (registrationOrdinal (replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence chain) picked) = registrationOrdinal original,
         generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)) (registrationGeneration original) =
           registrationGeneration picked))
    attach reached back = seal reached
      (trans (cong locatedActionOrdinal (replayGeneratedActionOriginCoherent (finiteDerivationOccurrenceCorrespondence chain) reached)) back)

    0 convert : (hit : LocatedActionOccurrence (OInsert child (ChildOf parent) component) target) ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) = registrationOrdinal original ->
      (picked : LocatedGeneratedRegistration child parent component target **
        (registrationOrdinal (replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence chain) picked) = registrationOrdinal original,
         generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain)) (registrationGeneration original) =
           registrationGeneration picked))
    convert (MkLocatedActionOccurrence before afterState leading edge tail action split) back =
      attach (MkLocatedGeneratedRegistration before afterState leading edge tail action split) back
