module DGamma.R221BAInvariantFinal

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221BAInvariantLogic
import DGamma.R221BAInvariantEndpoint
import DGamma.R221PairReadBA
import DGamma.CP5ConfluenceLocalDiamondSpike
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

||| The full nominal ReplayInvariantBundle inhabits the actually returned
||| BA trace. Every field has native proof capital, including independence.
export
0 r221BAReplayInvariantBundle : ReplayInvariantBundle Nat ToyKey ToyRuntime String ToyValue
  r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace (snd r220BAPlan))
r221BAReplayInvariantBundle = r221AssembleReplay r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (licensedTrace (snd r220BAPlan)) r220ReachedDiscipline r221BAHealth r221BAEndpointCapital r221BAIndependent
