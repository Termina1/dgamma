module DGamma.R231Cut16Body

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R227AttachedFirstSource
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The first edge of the old licensed right tail, now ending at actual cut 16.
public export
0 cut16RightFirst : Transitions (r213PairCut 15) (r213PairCut 16)
cut16RightFirst = MoreTransitions
  (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (OInsert 2 Root providerComponent) OInsertTag Refl) NoTransitions
