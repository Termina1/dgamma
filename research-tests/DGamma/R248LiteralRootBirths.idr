module DGamma.R248LiteralRootBirths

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
import DGamma.R248ToyControlRead
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Unlike the operational macro-origin map, this accepted candidate
||| couples the four literal external root birth generations in order.
||| Every skipped cell is native and individually proved not a root birth.
public export
0 r248LiteralRootBirths :
  ExternalRootBirthCorrespondence r248LiteralGenerationMap 0 (licensedTrace r213PairPlan) 0 (licensedTrace (snd r220BAPlan))
r248LiteralRootBirths =
  (MatchExternalRootBirth {root = 4} {component = r174ProvisionParent} _ _ _ _ Refl Refl Refl
   (MatchExternalRootBirth {root = 0} {component = r174ProvisionParent} _ _ _ _ Refl Refl Refl
   (skip (LBegin 4) (LBegin 0) _ _ _ _ Refl Refl Refl Refl
   (skip (OInsert 5 (ChildOf 4) providerComponent) (OInsert 1 (ChildOf 0) providerComponent) _ _ _ _ Refl Refl Refl Refl
   (skip (ORetire 5) (ORetire 1) _ _ _ _ Refl Refl Refl Refl
   (skip (LAdvance 4) (LAdvance 0) _ _ _ _ Refl Refl Refl Refl
   (skip (ORemove 5) (ORemove 1) _ _ _ _ Refl Refl Refl Refl
   (MatchExternalRootBirth {root = 6} {component = providerComponent} _ _ _ _ Refl Refl Refl
   (skip (ORetire 6) (ORetire 6) _ _ _ _ Refl Refl Refl Refl
   (skip (ORemove 6) (ORemove 6) _ _ _ _ Refl Refl Refl Refl
   (skip (LBegin 0) (LBegin 4) _ _ _ _ Refl Refl Refl Refl
   (skip (OInsert 1 (ChildOf 0) providerComponent) (OInsert 5 (ChildOf 4) providerComponent) _ _ _ _ Refl Refl Refl Refl
   (skip (ORetire 1) (ORetire 5) _ _ _ _ Refl Refl Refl Refl
   (skip (LAdvance 0) (LAdvance 4) _ _ _ _ Refl Refl Refl Refl
   (skip (ORemove 1) (ORemove 5) _ _ _ _ Refl Refl Refl Refl
   (MatchExternalRootBirth {root = 2} {component = providerComponent} _ _ _ _ Refl Refl Refl
   (skip (ORetire 2) (ORetire 2) _ _ _ _ Refl Refl Refl Refl
   (skip (ORemove 2) (ORemove 2) _ _ _ _ Refl Refl Refl Refl
   ExternalRootBirthCorrespondenceEnd))))))))))))))))))
  where
    0 skip :
      {leftStart, leftNext, leftEnd, rightStart, rightNext, rightEnd : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      {ordinal : Nat} -> (left, right : Action Nat ToyKey ToyValue ToyRuntime String) ->
      (leftEdge : Transition leftStart leftNext) -> (leftTail : Transitions leftNext leftEnd) ->
      (rightEdge : Transition rightStart rightNext) -> (rightTail : Transitions rightNext rightEnd) ->
      transitionAction leftEdge = left -> transitionAction rightEdge = right ->
      isExternalRootBirthAction left = False -> isExternalRootBirthAction right = False ->
      ExternalRootBirthCorrespondence r248LiteralGenerationMap (S ordinal) leftTail (S ordinal) rightTail ->
      ExternalRootBirthCorrespondence r248LiteralGenerationMap ordinal (MoreTransitions leftEdge leftTail) ordinal (MoreTransitions rightEdge rightTail)
    skip left right leftEdge leftTail rightEdge rightTail leftExact rightExact leftInternal rightInternal next =
      SkipLeftNonExternalRootBirth left leftEdge leftTail leftExact leftInternal
        (SkipRightNonExternalRootBirth right rightEdge rightTail rightExact rightInternal next)
