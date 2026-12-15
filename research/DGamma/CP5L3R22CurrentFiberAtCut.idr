module DGamma.CP5L3R22CurrentFiberAtCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A stamped name in this exact prefix denotes an actual current fiber.
||| Alignment of the remaining checked tape is read from the same split.
public export
0 l3r22CurrentFiberAtCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {rest : Transitions current finalState} ->
  {site : Nat} -> {index : RegistrationIndexState name} ->
  L3R22IndexPrefix nameEq whole rest site index ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (query : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} query (indexedLiveGenerations index) = Just stamp ->
  ( (fiber : Fiber name key value world error **
      lookupFiber @{nameEq} {name} {key} {value} {world} {error} query (registry current) = Just fiber),
    AlignedTransitions name key world error value nameEq keyEq rest )
l3r22CurrentFiberAtCut {name} {key} {world} {error} {value} {nameEq} {keyEq} {rest} {site} {index}
  scanned aligned query stamp found = case l3r22ReadLivePrefix scanned of
    (prior ** (same, _, live)) => case alignedAppendSplit prior rest
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym same) aligned) of
      (alignedPrior, alignedRest) =>
        (currentFiberFromEmptyScan name key world error value nameEq keyEq prior site
          (indexedLiveGenerations index) live alignedPrior query stamp found, alignedRest)
