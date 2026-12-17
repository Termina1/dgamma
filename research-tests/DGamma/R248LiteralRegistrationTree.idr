module DGamma.R248LiteralRegistrationTree

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R240SealedHead
import DGamma.R247ControlPhase
import DGamma.R248LiteralGenerationMap
import DGamma.R248CheckNoParentUnload
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The two genuine generated births are matched asynchronously, not in
||| physical word order. Each lives in its own never-unloaded parent
||| activation. The children themselves subsequently retire and are removed.
public export
0 r248LiteralRegistrationTree :
  RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) r248LiteralGenerationMap
    (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan))
r248LiteralRegistrationTree = MkRegistrationCorrespondenceByGeneration _ _
  (ordinary (OInsert 4 Root r174ProvisionParent) (OInsert 4 Root r174ProvisionParent) _ _ _ _ Refl Refl Refl Refl
   (ordinary (OInsert 0 Root r174ProvisionParent) (OInsert 0 Root r174ProvisionParent) _ _ _ _ Refl Refl Refl Refl
   (ordinary (LBegin 4) (LBegin 0) _ _ _ _ Refl Refl Refl Refl
   (QueueLeftGeneratedRegistration {child = 5} {parent = 4} {component = providerComponent} _ _ Refl (MkSurvivingRegistration (MkRegistrationActivation (MkRegistrationGeneration 4 0) 2) Refl (require 4 _ Refl))
   (QueueRightGeneratedRegistration {child = 1} {parent = 0} {component = providerComponent} _ _ Refl (MkSurvivingRegistration (MkRegistrationActivation (MkRegistrationGeneration 0 1) 2) Refl (require 0 _ Refl))
   (ordinary (ORetire 5) (ORetire 1) _ _ _ _ Refl Refl Refl Refl
   (ordinary (LAdvance 4) (LAdvance 0) _ _ _ _ Refl Refl Refl Refl
   (ordinary (ORemove 5) (ORemove 1) _ _ _ _ Refl Refl Refl Refl
   (ordinary (OInsert 6 Root providerComponent) (OInsert 6 Root providerComponent) _ _ _ _ Refl Refl Refl Refl
   (ordinary (ORetire 6) (ORetire 6) _ _ _ _ Refl Refl Refl Refl
   (ordinary (ORemove 6) (ORemove 6) _ _ _ _ Refl Refl Refl Refl
   (ordinary (LBegin 0) (LBegin 4) _ _ _ _ Refl Refl Refl Refl
   (MatchLeftWithPendingRight {child = 1} {parent = 0} {component = providerComponent} _ _ Refl
      (MkSurvivingRegistration (MkRegistrationActivation (MkRegistrationGeneration 0 1) 10) Refl (require 0 _ Refl)) []
      (MkRegistrationEvent 1 0 providerComponent (MkRegistrationGeneration 1 3) (Just (MkRegistrationActivation (MkRegistrationGeneration 0 1) 2)) 0) []
      (MkRegistrationEventMatch Refl (MkRegistrationActivation (MkRegistrationGeneration 0 1) 10) (MkRegistrationActivation (MkRegistrationGeneration 0 1) 2) Refl Refl Refl Refl Refl)
   (MatchRightWithPendingLeft {child = 5} {parent = 4} {component = providerComponent} _ _ Refl
      (MkSurvivingRegistration (MkRegistrationActivation (MkRegistrationGeneration 4 0) 10) Refl (require 4 _ Refl)) []
      (MkRegistrationEvent 5 4 providerComponent (MkRegistrationGeneration 5 3) (Just (MkRegistrationActivation (MkRegistrationGeneration 4 0) 2)) 0) []
      (MkRegistrationEventMatch Refl (MkRegistrationActivation (MkRegistrationGeneration 4 0) 2) (MkRegistrationActivation (MkRegistrationGeneration 4 0) 10) Refl Refl Refl Refl Refl)
   (ordinary (ORetire 1) (ORetire 5) _ _ _ _ Refl Refl Refl Refl
   (ordinary (LAdvance 0) (LAdvance 4) _ _ _ _ Refl Refl Refl Refl
   (ordinary (ORemove 1) (ORemove 5) _ _ _ _ Refl Refl Refl Refl
   (ordinary (OInsert 2 Root providerComponent) (OInsert 2 Root providerComponent) _ _ _ _ Refl Refl Refl Refl
   (ordinary (ORetire 2) (ORetire 2) _ _ _ _ Refl Refl Refl Refl
   (ordinary (ORemove 2) (ORemove 2) _ _ _ _ Refl Refl Refl Refl
   RegistrationCorrespondenceEnd))))))))))))))))))))
  where
    0 require : {before, end : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (parent : Nat) -> (tail : Transitions before end) ->
      isJust (r248CheckNoParentUnload (the (DecEq Nat) %search) parent tail) = True -> NoParentUnload parent tail
    require parent tail = consume (r248CheckNoParentUnload (the (DecEq Nat) %search) parent tail)
      where
        0 consume : (observed : Maybe (NoParentUnload parent tail)) -> isJust observed = True -> NoParentUnload parent tail
        consume Nothing positive = case positive of Refl impossible
        consume (Just noClose) positive = noClose

    0 ordinary :
      {leftStart, leftNext, leftEnd, rightStart, rightNext, rightEnd : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      {before : Nat} -> {leftIndex, rightIndex, leftEndIndex, rightEndIndex : RegistrationIndexState Nat} ->
      {pendingL, pendingR : List (RegistrationEvent Nat ToyKey ToyRuntime String ToyValue)} ->
      (left, right : Action Nat ToyKey ToyValue ToyRuntime String) ->
      (leftEdge : Transition leftStart leftNext) -> (leftTail : Transitions leftNext leftEnd) ->
      (rightEdge : Transition rightStart rightNext) -> (rightTail : Transitions rightNext rightEnd) ->
      transitionAction leftEdge = left -> transitionAction rightEdge = right ->
      isGeneratedRegistrationAction left = False -> isGeneratedRegistrationAction right = False ->
      RegistrationTraceCorrespondence (the (DecEq Nat) %search) r248LiteralGenerationMap
        (S before) (advanceRegistrationIndex @{the (DecEq Nat) %search} before left leftIndex) leftTail leftEndIndex
        (S before) (advanceRegistrationIndex @{the (DecEq Nat) %search} before right rightIndex) rightTail rightEndIndex pendingL pendingR ->
      RegistrationTraceCorrespondence (the (DecEq Nat) %search) r248LiteralGenerationMap
        before leftIndex (MoreTransitions leftEdge leftTail) leftEndIndex
        before rightIndex (MoreTransitions rightEdge rightTail) rightEndIndex pendingL pendingR
    ordinary left right leftEdge leftTail rightEdge rightTail leftExact rightExact leftOrdinary rightOrdinary next =
      SkipLeftNonRegistration left leftEdge leftTail leftExact leftOrdinary
        (SkipRightNonRegistration right rightEdge rightTail rightExact rightOrdinary next)
