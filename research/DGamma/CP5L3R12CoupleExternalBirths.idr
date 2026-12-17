module DGamma.CP5L3R12CoupleExternalBirths

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R12CoupleKeptExternal
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12InternalNotRootBirth
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the distinct historical-birth field. The only map premise is
||| on actual root-birth entries of the shared physical external word.
public export
0 l3r12CoupleExternalBirths : {nameEq : DecEq Nat} -> {mapping : RegistrationGenerationBijection Nat} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {leftAt, rightAt : Nat} -> {events : List (Nat, Action Nat Void (const Unit) Unit Void)} ->
  L3R12ExternalInputWord nameEq leftAt left events -> L3R12ExternalInputWord nameEq rightAt right events ->
  (0 rootStamp : (ordinal, actor : Nat) -> (component : Component Void (const Unit) Unit Void) ->
    Elem (ordinal, OInsert actor Root component) events ->
    generationForward mapping (MkRegistrationGeneration actor ordinal) = MkRegistrationGeneration actor ordinal) ->
  ExternalRootBirthCorrespondence mapping leftAt left rightAt right
l3r12CoupleExternalBirths (L3R12ExternalSkip edge tail internal later) right rootStamp =
  SkipLeftNonExternalRootBirth (transitionAction edge) edge tail Refl (l3r12InternalNotRootBirth internal)
    (l3r12CoupleExternalBirths later right rootStamp)
l3r12CoupleExternalBirths left (L3R12ExternalSkip edge tail internal later) rootStamp =
  SkipRightNonExternalRootBirth (transitionAction edge) edge tail Refl (l3r12InternalNotRootBirth internal)
    (l3r12CoupleExternalBirths left later rootStamp)
l3r12CoupleExternalBirths L3R12ExternalEnd L3R12ExternalEnd rootStamp = ExternalRootBirthCorrespondenceEnd
l3r12CoupleExternalBirths {leftAt} (L3R12ExternalKeep {events = remaining} action leftEdge leftTail leftRoot leftExact leftLater)
  (L3R12ExternalKeep _ rightEdge rightTail rightRoot rightExact rightLater) rootStamp =
  l3r12CoupleKeptExternal leftEdge leftTail rightEdge rightTail leftRoot leftExact rightExact
    (\actor, component, exact => rootStamp leftAt actor component
      (replace {p = \op => Elem (leftAt, op) ((leftAt, action) :: remaining)} exact Here))
    (l3r12CoupleExternalBirths leftLater rightLater (\site, actor, component, member =>
      rootStamp site actor component (There member)))
