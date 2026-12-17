module DGamma.R221BABlockFields

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.Core
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Complete lifecycle coverage of the exact native BA trace by [0,4].
export
0 r221BALifecycleCoverage : LifecycleActorsCovered [0,4] (licensedTrace (snd r220BAPlan))
r221BALifecycleCoverage = require
  (r221CheckCoverage (the (DecEq Nat) %search) [0,4] (licensedTrace (snd r220BAPlan))) Refl
  where
    0 require : (observed : Maybe (LifecycleActorsCovered [0,4] (licensedTrace (snd r220BAPlan)))) ->
      isJust observed = True -> LifecycleActorsCovered [0,4] (licensedTrace (snd r220BAPlan))
    require Nothing positive = case positive of Refl impossible
    require (Just evidence) positive = evidence

||| Both exact owning prefixes and whole attached bodies have the intended
||| native lengths. The open edge is additional to the seven-edge body.
export
0 r221BABlockPositions :
  (transitionCount (traceBeforeBlock r221BABlock0) = 2,
   transitionCount (blockBody r221BABlock0) = 7,
   transitionCount (traceBeforeBlock r221BABlock4) = 10,
   transitionCount (blockBody r221BABlock4) = 7)
r221BABlockPositions = (Refl, Refl, Refl, Refl)

||| Constructor-facing block selection for the reached order, not an AB
||| selector at a renamed index. The impossible cases use membership only.
export
0 r221BABlockFor : (actor : Nat) -> Elem actor [0,4] ->
  LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) actor (licensedTrace (snd r220BAPlan))
r221BABlockFor 0 member = r221BABlock0
r221BABlockFor 4 member = r221BABlock4
r221BABlockFor (S Z) member = case member of
  Here impossible
  There following => case following of Here impossible; There absent => void (uninhabited absent)
r221BABlockFor (S (S Z)) member = case member of
  Here impossible
  There following => case following of Here impossible; There absent => void (uninhabited absent)
r221BABlockFor (S (S (S Z))) member = case member of
  Here impossible
  There following => case following of Here impossible; There absent => void (uninhabited absent)
r221BABlockFor (S (S (S (S (S more))))) member = case member of
  Here impossible
  There following => case following of Here impossible; There absent => void (uninhabited absent)

||| The selected BA blocks follow [0,4], with the actual intervening trace
||| empty. This is native BlockBefore, which includes the exact trace identity.
export
0 r221BABlocksOrdered : (early, late : Nat) -> (earlyIn : Elem early [0,4]) -> (lateIn : Elem late [0,4]) ->
  BeforeIn early late [0,4] ->
  BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (licensedTrace (snd r220BAPlan)) early late (r221BABlockFor early earlyIn) (r221BABlockFor late lateIn)
r221BABlocksOrdered _ _ earlyIn lateIn (BeforeHere following) = case following of
  Here => MkBlockBefore NoTransitions Refl
  There absent => void (uninhabited absent)
r221BABlocksOrdered _ _ earlyIn lateIn (BeforeThere following) = case following of
  BeforeHere absent => void (uninhabited absent)
  BeforeThere absent => case absent of BeforeHere m impossible; BeforeThere m impossible

||| The complete physical ranges at [2,10) and [10,18) cannot share a
||| coordinate, even when some distinct native edges have similar actions.
export
0 r221BABlockRangesDisjoint : (early, late : Nat) ->
  (earlyIn : Elem early [0,4]) -> (lateIn : Elem late [0,4]) -> BeforeIn early late [0,4] ->
  (earlyPosition, latePosition : Nat) ->
  LTE (S earlyPosition) (S (transitionCount (blockBody (r221BABlockFor early earlyIn)))) ->
  LTE (S latePosition) (S (transitionCount (blockBody (r221BABlockFor late lateIn)))) ->
  Not (transitionCount (traceBeforeBlock (r221BABlockFor early earlyIn)) + earlyPosition =
       transitionCount (traceBeforeBlock (r221BABlockFor late lateIn)) + latePosition)
r221BABlockRangesDisjoint _ _ earlyIn lateIn (BeforeHere following) i j ibound jbound =
  case following of
    Here => r221TwoEpisodeRanges i j ibound jbound
    There absent => void (uninhabited absent)
r221BABlockRangesDisjoint _ _ earlyIn lateIn (BeforeThere following) i j ibound jbound = case following of
  BeforeHere absent => void (uninhabited absent)
  BeforeThere absent => case absent of BeforeHere m impossible; BeforeThere m impossible
