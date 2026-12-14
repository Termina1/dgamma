module DGamma.CP5L3R7ClosedRootParentImage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7ExternalRootBirthImage
import DGamma.CP5L3R7LocateObservedAction
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Positive history transport for the ROOT case of the actual discard-arm
||| parent. The other tape has this exact root generation and component.
||| It need not be the parent selected by an unrelated discard arm there.
export
0 l3r7ClosedRootParentImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {mapping : RegistrationGenerationBijection name} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  (roots : ExternalRootBirthCorrespondence mapping Z left Z right) ->
  {stamp : RegistrationGeneration name} ->
  (closed : L3R6ScannerDiscardOrigin name key world error value nameEq left Z left stamp) ->
  (0 rooted : currentBirthParent (discardParentBirth closed) = Root) ->
  (image : LocatedActionOccurrence (OInsert (discardParent closed) Root (currentBirthComponent (discardParentBirth closed))) right **
    generationForward mapping (activationParentGeneration (discardActivation closed)) = locatedRegistrationGeneration image)
l3r7ClosedRootParentImage {name} {key} {world} {error} {value} {mapping} {left} {right} roots closed rooted =
  case l3r7ExternalRootBirthImage roots (discardParent closed) (currentBirthComponent (discardParentBirth closed))
    (locatedActionOrdinal (currentLocatedBirth (discardParentBirth closed)))
    (trans (rawClosingActionAtLocated name key world error value left
      (OInsert (discardParent closed) (currentBirthParent (discardParentBirth closed))
        (currentBirthComponent (discardParentBirth closed))) (currentLocatedBirth (discardParentBirth closed)))
      (cong (\owner => Just (OInsert (discardParent closed) owner (currentBirthComponent (discardParentBirth closed)))) rooted)) of
    (site ** (found, mapped)) =>
      case l3r7LocateObservedAction right site
        (OInsert (discardParent closed) Root (currentBirthComponent (discardParentBirth closed))) found of
        (image ** exact) => (image ** trans
          (cong (generationForward mapping) (currentBirthStampExact (discardParentBirth closed)))
          (trans mapped (cong (MkRegistrationGeneration (discardParent closed)) (sym exact))))
