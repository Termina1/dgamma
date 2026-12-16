module DGamma.CP5L3R23ClassifyLiveOrigin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R23BirthDisposition
import DGamma.CP5L3R23CurrentBirthReadback
import DGamma.CP5L3R23CurrentNativeBirth
import DGamma.CP5L3R23DispositionForOrigin
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R23ScanPhysicalBirth
import DGamma.CP5O20GlobalActivationHistorySpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a real final live-stamp lookup back to its physical birth. At a
||| generated origin, classify the same site in the same native scan, then
||| recover any retained cut using the membership that traversal produced.
public export
0 l3r23ClassifyLiveOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {finalIndex : RegistrationIndexState name} ->
  {whole : Transitions initial finalState} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just stamp ->
  (birth : CurrentGenerationBirth name key world error value whole child stamp **
    L3R23DispositionForOrigin nameEq whole events child (generationBirthOrdinal stamp)
      (currentBirthComponent birth) (currentBirthParent birth))
l3r23ClassifyLiveOrigin {name} {key} {world} {error} {value} {nameEq} {whole} {events} scan child stamp current =
  classify (l3r23CurrentNativeBirth scan child stamp current)
  where
    0 classify : (birth : CurrentGenerationBirth name key world error value whole child stamp) ->
      (original : CurrentGenerationBirth name key world error value whole child stamp **
        L3R23DispositionForOrigin nameEq whole events child (generationBirthOrdinal stamp)
          (currentBirthComponent original) (currentBirthParent original))
    classify (MkCurrentGenerationBirth Root component located stamped) =
      (MkCurrentGenerationBirth Root component located stamped ** ())
    classify (MkCurrentGenerationBirth (ChildOf parent) component located stamped) =
      case l3r23ScanPhysicalBirth scan child parent component (generationBirthOrdinal stamp)
        (l3r23CurrentBirthReadback (MkCurrentGenerationBirth (ChildOf parent) component located stamped)) of
          Left (event ** (member, exactChild, exactParent, exactComponent, exactStamp)) =>
            (MkCurrentGenerationBirth (ChildOf parent) component located stamped **
              L3R23RetainedAtBirth event member (l3r22LocateRetainedCut scan event member)
                exactChild exactParent exactComponent exactStamp)
          Right closed => (MkCurrentGenerationBirth (ChildOf parent) component located stamped **
            L3R23DiscardedAtBirth closed)
