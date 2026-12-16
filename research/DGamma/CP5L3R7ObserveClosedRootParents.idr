module DGamma.CP5L3R7ObserveClosedRootParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7ClosedRootMatchNecessary
import DGamma.CP5L3R7ClosedSameRootMetadata
import DGamma.CP5L3R7ReverseExternalBirths
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine root-history solver on the two actual closed origins. For at
||| least one root, either obtain the actual generation/parent-component
||| agreement, or refute that generation agreement. The BOTH-generated
||| branch only reports the two native ancestry observations.
export
0 l3r7ObserveClosedRootParents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  (roots : ExternalRootBirthCorrespondence mapping Z left Z right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  {leftStamp, rightStamp : RegistrationGeneration name} ->
  (closedL : L3R6ScannerDiscardOrigin name key world error value nameEq left Z left leftStamp) ->
  (closedR : L3R6ScannerDiscardOrigin name key world error value nameEq right Z right rightStamp) ->
  Either
    (leftAncestor : name ** rightAncestor : name **
      (currentBirthParent (discardParentBirth closedL) = ChildOf leftAncestor,
       currentBirthParent (discardParentBirth closedR) = ChildOf rightAncestor))
    (Either
      (Not (generationForward mapping (activationParentGeneration (discardActivation closedL)) =
        activationParentGeneration (discardActivation closedR)))
      ( generationForward mapping (activationParentGeneration (discardActivation closedL)) =
          activationParentGeneration (discardActivation closedR),
        (currentBirthParent (discardParentBirth closedL), currentBirthComponent (discardParentBirth closedL)) =
          (currentBirthParent (discardParentBirth closedR), currentBirthComponent (discardParentBirth closedR))))
l3r7ObserveClosedRootParents {name} {nameEq} {mapping} roots uniqueL uniqueR closedL closedR =
  observeLeft (currentBirthParent (discardParentBirth closedL)) Refl
  where
    Agreement : Type
    Agreement = generationForward mapping (activationParentGeneration (discardActivation closedL)) =
      activationParentGeneration (discardActivation closedR)

    Shape : Type
    Shape = (currentBirthParent (discardParentBirth closedL), currentBirthComponent (discardParentBirth closedL)) =
      (currentBirthParent (discardParentBirth closedR), currentBirthComponent (discardParentBirth closedR))

    Survey : Type
    Survey = Either (leftAncestor : name ** rightAncestor : name **
        (currentBirthParent (discardParentBirth closedL) = ChildOf leftAncestor,
         currentBirthParent (discardParentBirth closedR) = ChildOf rightAncestor))
      (Either (Not Agreement) (Agreement, Shape))

    0 leftRoot : currentBirthParent (discardParentBirth closedL) = Root -> Survey
    leftRoot rooted = case decEq @{nameEq} (discardParent closedL) (discardParent closedR) of
      Yes same => case l3r7ClosedSameRootMetadata roots uniqueR closedL closedR rooted same of
        (matched, shape) => Right (Right (matched, trans
          (cong (\owner => (owner, currentBirthComponent (discardParentBirth closedL))) rooted) shape))
      No distinct => Right (Left (\attempt => distinct
        (fst (l3r7ClosedRootMatchNecessary roots uniqueR closedL closedR rooted attempt))))

    0 rightRoot : currentBirthParent (discardParentBirth closedR) = Root -> Survey
    rightRoot rooted = case decEq @{nameEq} (discardParent closedR) (discardParent closedL) of
      Yes same => case l3r7ClosedSameRootMetadata (l3r7ReverseExternalBirths roots) uniqueL closedR closedL rooted same of
        (backwards, shape) => Right (Right
          (trans (cong (generationForward mapping) (sym backwards))
             (generationRightInverse mapping (activationParentGeneration (discardActivation closedR))),
           sym (trans (cong (\owner => (owner, currentBirthComponent (discardParentBirth closedR))) rooted) shape)))
      No distinct => Right (Left (\attempt => distinct
        (fst (l3r7ClosedRootMatchNecessary (l3r7ReverseExternalBirths roots) uniqueL closedR closedL rooted
          (trans (cong (generationBackward mapping) (sym attempt))
            (generationLeftInverse mapping (activationParentGeneration (discardActivation closedL))))))))

    0 observeRight : (leftAncestor : name) ->
      currentBirthParent (discardParentBirth closedL) = ChildOf leftAncestor ->
      (role : Parent name) -> currentBirthParent (discardParentBirth closedR) = role -> Survey
    observeRight leftAncestor leftExact Root rightExact = rightRoot rightExact
    observeRight leftAncestor leftExact (ChildOf rightAncestor) rightExact =
      Left (leftAncestor ** rightAncestor ** (leftExact, rightExact))

    0 observeLeft : (role : Parent name) -> currentBirthParent (discardParentBirth closedL) = role -> Survey
    observeLeft Root exact = leftRoot exact
    observeLeft (ChildOf ancestor) exact = observeRight ancestor exact
      (currentBirthParent (discardParentBirth closedR)) Refl
