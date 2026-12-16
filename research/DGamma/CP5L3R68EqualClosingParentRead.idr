module DGamma.CP5L3R68EqualClosingParentRead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R39FrameClosingBirthParent
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Different certificates at the same selected closing site read the same
||| parent generation. Only the two actual framed lookups are compared.
public export
0 l3r68EqualClosingParentRead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  {child, parent : name} -> {component : Component key value world error} -> {site : Nat} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  lookupCurrentGeneration @{nameEq} child (indexedLiveGenerations finalIndex) = Just (MkRegistrationGeneration child site) ->
  (observed, checked : L3R23ClosingCut nameEq tape child parent component site) ->
  activationParentGeneration (deletedActivation (closureAtBirth observed)) =
    activationParentGeneration (deletedActivation (closureAtBirth checked))
l3r68EqualClosingParentRead scanned aligned current observed checked =
  case l3r39FrameClosingBirthParent scanned aligned observed current of
    (_ ** (_, _, _, observedParent)) => case l3r39FrameClosingBirthParent scanned aligned checked current of
      (_ ** (_, _, _, checkedParent)) => justInjective (trans (sym observedParent) checkedParent)
