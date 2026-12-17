module DGamma.R247R213ObservedChildRelease

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import DGamma.R213TwoProvisionPlan
import DGamma.R247FindSharedProvision
import DGamma.R247FindNativeChildRelease
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently scanning the actual R213 owner-4 core finds the genuine
||| child-5 Remove, with shared ServiceA and local ordinal 3; no legacy
||| forcing packet enters this computation.
public export
0 r247R213ObservedChildRelease :
  map (\release => (releasedChild release, sharedProvision release, locatedActionOrdinal (releaseOccurrence release)))
    (r247FindNativeChildRelease (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 providerComponent
      (licensedTrace r213PairLeftCore)) = Just (5, ServiceA, 3)
r247R213ObservedChildRelease = Refl
