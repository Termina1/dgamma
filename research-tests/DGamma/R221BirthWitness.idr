module DGamma.R221BirthWitness

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221PhysicalOccurrence
import DGamma.R221BirthTransport
import DGamma.CP5RawClosingRankSpike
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

||| Typed birth transport from any authentic AB birth. No BA birth is an
||| input: the actual BA O-Insert is found by the physical slot of the AB one.
export
0 r221ForwardBirth :
  {n : Nat} -> {parent : Parent Nat} -> {component : Component ToyKey ToyValue ToyRuntime String} ->
  (source : LocatedActionOccurrence (OInsert n parent component) (licensedTrace r213PairPlan)) ->
  (target : LocatedActionOccurrence
    (OInsert (renameForward r220NameSwap n) (r221MappedParent (renameForward r220NameSwap) parent) component)
    (licensedTrace (snd r220BAPlan)) **
    (locatedActionOrdinal target = renameForward r220PositionSwap (locatedActionOrdinal source),
     transitionTag (locatedTransition target) = transitionTag (locatedTransition source),
     generationForward r220GenerationSwap (locatedRegistrationGeneration source) = locatedRegistrationGeneration target,
     generationBackward r220GenerationSwap (locatedRegistrationGeneration target) = locatedRegistrationGeneration source))
r221ForwardBirth {parent = Root} source = case r221ForwardOccurrence source of
  (target ** (position, tag)) => case r220BirthStamp source target position of
    (forward, backward) => (target ** (position, tag, forward, backward))
r221ForwardBirth {parent = ChildOf _} source = case r221ForwardOccurrence source of
  (target ** (position, tag)) => case r220BirthStamp source target position of
    (forward, backward) => (target ** (position, tag, forward, backward))
