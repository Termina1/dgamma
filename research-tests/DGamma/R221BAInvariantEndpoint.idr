module DGamma.R221BAInvariantEndpoint

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221BAInvariantLogic
import DGamma.CP3Support
import DGamma.CP4Support
import DGamma.CP4SupportQuiescence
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

||| Exact health/checker fields of the returned native BA trace (A23).
export
0 r221BAHealth :
  (registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r213PairCut 0) = True,
   bindings (registry (r213PairCut 0)) = [],
   registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (fst r220BAPlan) = True,
   quiet @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (fst r220BAPlan) = True,
   noFailedFibers (fst r220BAPlan) = True, TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace (snd r220BAPlan)))
r221BAHealth = r221SecondHealth (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan)) r220ReachedHealth

||| Actual BA rank increase, acyclicity, well-founded support and active
||| characterization obtained on the reached endpoint, not on renamed AB.
export
0 r221BAEndpointCapital :
  (RegistryProtocolRanked r174ProvisionProtocol (the (DecEq Nat) %search) (fst r220BAPlan),
   RegistryParentRanksIncrease r174ProvisionProtocol (the (DecEq Nat) %search) (fst r220BAPlan),
   PrecedenceAcyclic (the (DecEq Nat) %search) (fst r220BAPlan), SupportWellFounded (the (DecEq Nat) %search) (fst r220BAPlan),
   SupportMatchesActive (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (fst r220BAPlan))
r221BAEndpointCapital = r221EndpointCapital r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (licensedTrace (snd r220BAPlan)) r220ReachedDiscipline r221BAHealth
