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
