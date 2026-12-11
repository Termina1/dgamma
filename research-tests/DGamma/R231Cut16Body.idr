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

||| These controls remain in the physical outside suffix, not erased.
public export
0 cut16RightSuffix : Transitions (r213PairCut 16) (r213PairCut 18)
cut16RightSuffix = MoreTransitions
  (Fired {afterState = r213PairCut 17} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (ORetire 2) ORetireTag Refl)
  (MoreTransitions
    (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORemove 2) ORemoveTag Refl) NoTransitions)

||| A literal split of the old tail, including its native dictionaries and tags.
public export
0 cut16TailSplit : appendTransitions cut16RightFirst cut16RightSuffix = licensedTrace r213PairRightTail
cut16TailSplit = Refl
