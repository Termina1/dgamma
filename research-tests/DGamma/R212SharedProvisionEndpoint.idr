module DGamma.R212SharedProvisionEndpoint

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Section3Example
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R212SharedProvisionTrace
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The complete source reaches a quiet, failure-free, well-formed endpoint
||| with both original selected actors active. Empty origin is checked here
||| alongside those scalar fields; no rank/discipline record is fabricated.
public export
0 r212OriginalBoundaryFacts :
  (bindings (registry (r212FixtureState 0)) = [],
   registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r212FixtureState 0) = True,
   registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r212FixtureState 12) = True,
   quiet @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r212FixtureState 12) = True,
   noFailedFibers (r212FixtureState 12) = True,
   supportedActiveAt @{the (DecEq Nat) %search} 4 (r212FixtureState 12) = True,
   supportedActiveAt @{the (DecEq Nat) %search} 0 (r212FixtureState 12) = True)
r212OriginalBoundaryFacts = (Refl, Refl, Refl, Refl, Refl, Refl, Refl)
