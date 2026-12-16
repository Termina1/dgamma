module DGamma.CP5L3R68ObservedClosingParentBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23CurrentNativeBirth
import DGamma.CP5L3R39FrameClosingBirthParent
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the observed closing activation's parent stamp back to its own
||| physical upstream insertion. Framing through the current child ensures
||| this is the same parent generation at the closing birth and endpoint;
||| a previous birth of the same raw key cannot be selected instead.
public export
0 l3r68ObservedClosingParentBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {child, parent : name} -> {component : Component key value world error} -> {site : Nat} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (cut : L3R23ClosingCut nameEq tape child parent component site) ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just (MkRegistrationGeneration child site) ->
  CurrentGenerationBirth name key world error value tape parent
    (activationParentGeneration (deletedActivation (closureAtBirth cut)))
l3r68ObservedClosingParentBirth {parent} scanned aligned cut childCurrent =
  case l3r39FrameClosingBirthParent scanned aligned cut childCurrent of
    (_ ** (_, _, _, exactParent)) => l3r23CurrentNativeBirth scanned parent
      (activationParentGeneration (deletedActivation (closureAtBirth cut))) exactParent
