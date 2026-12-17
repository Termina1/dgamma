module DGamma.R221PairReadReturn

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221PhysicalOccurrence
import DGamma.R221BirthTransport
import DGamma.R221PairReadStamp
import DGamma.R221PairReadEvidence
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

||| Typed birth transport from any authentic BA birth, with the returning
||| AB occurrence, its inverse coordinate and both actual generation stamps.
export
0 r221BackwardBirth :
  {n : Nat} -> {parent : Parent Nat} -> {component : Component ToyKey ToyValue ToyRuntime String} ->
  (target : LocatedActionOccurrence (OInsert n parent component) (licensedTrace (snd r220BAPlan))) ->
  (source : LocatedActionOccurrence
    (OInsert (renameBackward r220NameSwap n) (r221MappedParent (renameBackward r220NameSwap) parent) component)
    (licensedTrace r213PairPlan) **
    (locatedActionOrdinal source = renameBackward r220PositionSwap (locatedActionOrdinal target),
     transitionTag (locatedTransition source) = transitionTag (locatedTransition target),
     generationBackward r220GenerationSwap (locatedRegistrationGeneration target) = locatedRegistrationGeneration source,
     generationForward r220GenerationSwap (locatedRegistrationGeneration source) = locatedRegistrationGeneration target))
r221BackwardBirth {parent = Root} target =
  r221ExtendLocatedEvidence
    {coordinate = \hit => locatedActionOrdinal hit = renameBackward r220PositionSwap (locatedActionOrdinal target)}
    {sameTag = \hit => transitionTag (locatedTransition hit) = transitionTag (locatedTransition target)}
    {extra = \hit => (generationBackward r220GenerationSwap (locatedRegistrationGeneration target) = locatedRegistrationGeneration hit,
                      generationForward r220GenerationSwap (locatedRegistrationGeneration hit) = locatedRegistrationGeneration target)}
    (r221BackwardOccurrence target)
    (r221ReverseStamp (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan)) r220NameSwap r220PositionSwap
      r220GenerationSwap r220BirthStamp target)
r221BackwardBirth {parent = ChildOf owner} target =
  r221ExtendLocatedEvidence
    {coordinate = \hit => locatedActionOrdinal hit = renameBackward r220PositionSwap (locatedActionOrdinal target)}
    {sameTag = \hit => transitionTag (locatedTransition hit) = transitionTag (locatedTransition target)}
    {extra = \hit => (generationBackward r220GenerationSwap (locatedRegistrationGeneration target) = locatedRegistrationGeneration hit,
                      generationForward r220GenerationSwap (locatedRegistrationGeneration hit) = locatedRegistrationGeneration target)}
    (r221BackwardOccurrence target)
    (r221ReverseStamp (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan)) r220NameSwap r220PositionSwap
      r220GenerationSwap r220BirthStamp target)
