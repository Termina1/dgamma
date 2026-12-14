module DGamma.CP5L3R8DiscardParentCoordinate

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R6ScannerClosingMetadata
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R8DiscardCut
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the raw coordinate of the next native stamp on one side only.
export
0 l3r8DiscardParentCoordinate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (tape : Transitions initial finalState) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq tape) ->
  {stamp : RegistrationGeneration name} ->
  (cut : L3R8DiscardCut name key world error value nameEq tape stamp) ->
  generationName (activationParentGeneration (discardActivation (cutOrigin cut))) = deletedParent (cutClosing cut)
l3r8DiscardParentCoordinate nameEq keyEq tape unique {stamp} cut =
  trans (cong generationName (currentBirthStampExact (discardParentBirth (cutOrigin cut))))
    (cong fst (l3r6ScannerClosingMetadata nameEq keyEq tape stamp unique (cutOrigin cut) (cutClosing cut)))
