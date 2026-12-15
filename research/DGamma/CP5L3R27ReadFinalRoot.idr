module DGamma.CP5L3R27ReadFinalRoot

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R27FinalCellFromLocatedBirth
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read Root on the actual final cell, rather than assuming the static
||| type of a final peer from its historical root-insertion label alone.
public export
0 l3r27ReadFinalRoot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex whole finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  {actor : name} -> {stamp : RegistrationGeneration name} ->
  (birth : CurrentGenerationBirth name key world error value whole actor stamp) ->
  currentBirthParent birth = Root ->
  lookupCurrentGeneration @{nameEq} actor (indexedLiveGenerations finalIndex) = Just stamp ->
  (cell : Fiber name key value world error **
    (lookupFiber @{nameEq} actor (registry finalState) = Just cell, fiberParent cell = Root))
l3r27ReadFinalRoot scan aligned birth external readback = case l3r23NativeGenerationProjection scan of
  (_ ** scanned) => case l3r27FinalCellFromLocatedBirth scanned aligned (currentLocatedBirth birth)
    (cong generationBirthOrdinal (currentBirthStampExact birth)) readback of
      (cell ** (found, _, parentAtBirth)) => (cell ** (found, trans parentAtBirth external))
