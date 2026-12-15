module DGamma.CP5L3R26ClosingRowFromCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R26ClosingCutDiscardMember
import DGamma.CP5L3R26ClosingFinalCell
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce a literal R18 exception row at the queried live key. This is
||| stamp-specific: a previous discarded generation of that key is not
||| enough. No retirement, childlessness, inactivity or inertness is used.
public export
0 l3r26ClosingRowFromCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  {child, parent : name} -> {stamp : RegistrationGeneration name} ->
  (origin : CurrentGenerationBirth name key world error value whole child stamp) ->
  L3R23ClosingCut nameEq whole child parent (currentBirthComponent origin) (generationBirthOrdinal stamp) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just stamp ->
  (row : L3R18ClosingRow nameEq (indexedLiveGenerations finalIndex) (indexedDeletedGenerations finalIndex) finalState child **
    ordinal row = generationBirthOrdinal stamp)
l3r26ClosingRowFromCut {nameEq} {finalIndex} {finalState} {child} {parent} {stamp} scanned aligned origin cut found =
  finish (trans found (cong Just (atOwnOrdinal (currentBirthStampExact origin))))
  where
    0 atOwnOrdinal : {site : Nat} -> stamp = MkRegistrationGeneration child site ->
      stamp = MkRegistrationGeneration child (generationBirthOrdinal stamp)
    atOwnOrdinal exact = trans exact
      (cong (MkRegistrationGeneration child) (sym (cong generationBirthOrdinal exact)))

    0 finish : lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) =
      Just (MkRegistrationGeneration child (generationBirthOrdinal stamp)) ->
      (row : L3R18ClosingRow nameEq (indexedLiveGenerations finalIndex) (indexedDeletedGenerations finalIndex) finalState child **
        ordinal row = generationBirthOrdinal stamp)
    finish current = case l3r26ClosingFinalCell scanned aligned cut current of
      (cell ** (readback, _, owned)) =>
        (MkL3R18ClosingRow (generationBirthOrdinal stamp) current
          (l3r26ClosingCutDiscardMember scanned cut) parent cell readback owned ** Refl)
