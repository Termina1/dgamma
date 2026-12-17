module DGamma.CP5L3R7ClosedRootMatchNecessary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7ClosedRootParentImage
import DGamma.CP5L3R7ClosedSameRootMetadata
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The converse at a real closed root parent. A same-generation assertion
||| must use that fixed external actor on the other tape, preserving its
||| exact root metadata. This will rule out the observed root/generated case.
export
0 l3r7ClosedRootMatchNecessary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  (roots : ExternalRootBirthCorrespondence mapping Z left Z right) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  {leftStamp, rightStamp : RegistrationGeneration name} ->
  (closedL : L3R6ScannerDiscardOrigin name key world error value nameEq left Z left leftStamp) ->
  (closedR : L3R6ScannerDiscardOrigin name key world error value nameEq right Z right rightStamp) ->
  (0 rooted : currentBirthParent (discardParentBirth closedL) = Root) ->
  (0 matched : generationForward mapping (activationParentGeneration (discardActivation closedL)) =
      activationParentGeneration (discardActivation closedR)) ->
  ( discardParent closedL = discardParent closedR,
    (Root, currentBirthComponent (discardParentBirth closedL)) =
      (currentBirthParent (discardParentBirth closedR), currentBirthComponent (discardParentBirth closedR)))
l3r7ClosedRootMatchNecessary roots unique closedL closedR rooted matched =
  case l3r7ClosedRootParentImage roots closedL rooted of
    (image ** exact) => connect (cong generationName
      (trans (sym exact) (trans matched (currentBirthStampExact (discardParentBirth closedR)))))
  where
    0 connect : discardParent closedL = discardParent closedR ->
      ( discardParent closedL = discardParent closedR,
        (Root, currentBirthComponent (discardParentBirth closedL)) =
          (currentBirthParent (discardParentBirth closedR), currentBirthComponent (discardParentBirth closedR)))
    connect shared = (shared, snd (l3r7ClosedSameRootMetadata roots unique closedL closedR rooted shared))
