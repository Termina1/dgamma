module DGamma.CP5L3R9MinimumBeforeParentRecovery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R9BirthSuffixReadback
import DGamma.CP5L3R9FirstRetirement
import DGamma.CP5L3R9LocatedBirthDiscipline
import DGamma.CP5L3R9ProvenanceBeforeRecovery
import DGamma.CP5L3R9RecoveryOrdinal
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Control.Relation
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The original minimum precedes every actual parent recovery after this
||| birth. This bounds a control interval, not an iterator position in it.
export
0 l3r9MinimumBeforeParentRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) -> (0 discipline : RegistrationDiscipline protocol nameEq tape) ->
  {stamp : RegistrationGeneration name} ->
  (closed : DeletedGenerationClassification name key world error value nameEq tape stamp) ->
  (first : L3R9FirstRetirement (generationName stamp) (S (generationBirthOrdinal stamp)) tape) ->
  (site : Nat) -> (0 recovery : L3R9RecoveryOrdinal (deletedParent closed) site (afterRegistration (deletedOccurrence closed))) ->
  LT (retirementOrdinal first) (S (generationBirthOrdinal stamp) + site)
l3r9MinimumBeforeParentRecovery {name} {key} {world} {error} {value}
  nameEq protocol tape discipline {stamp} closed first site recovery =
  case l3r9ProvenanceBeforeRecovery (snd (l3r9LocatedBirthDiscipline protocol nameEq (deletedOccurrence closed) discipline)) recovery of
    (ordinal ** (earlier, readback)) => transitive
      (LTESucc (retirementFirst first (S (registrationOrdinal (deletedOccurrence closed)) + ordinal)
        (replace {p = \born => LTE (S born) (S (registrationOrdinal (deletedOccurrence closed)) + ordinal)}
          exactBirth (lower (S (registrationOrdinal (deletedOccurrence closed))) ordinal))
        (trans (l3r9BirthSuffixReadback (deletedOccurrence closed) ordinal) readback)))
      (replace {p = \born => LT (S (registrationOrdinal (deletedOccurrence closed)) + ordinal) (S born + site)}
        exactBirth (shift (S (registrationOrdinal (deletedOccurrence closed))) ordinal site earlier))
  where
    0 exactBirth : registrationOrdinal (deletedOccurrence closed) = generationBirthOrdinal stamp
    exactBirth = cong generationBirthOrdinal (deletedOccurrenceGeneration closed)

    0 lower : (start, width : Nat) -> LTE start (start + width)
    lower Z _ = LTEZero
    lower (S start) width = LTESucc (lower start width)

    0 shift : (start, x, y : Nat) -> LT x y -> LT (start + x) (start + y)
    shift Z x y earlier = earlier
    shift (S start) x y earlier = LTESucc (shift start x y earlier)
