module DGamma.R247R213InspectLeft

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import DGamma.R213TwoProvisionPlan
import DGamma.R247InspectInlineAttachedOwner
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Run the inspector on the authentic R213 source, where owner 4's
||| generated child 5 is retired and removed before root 6, and the two
||| controls of root 6 really are contiguous before the next owner Begin.
||| The pre-existing block and grammar values are deliberately not imported.
public export
0 r247R213InspectLeft : Maybe (LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 (licensedTrace r213PairPlan))
r247R213InspectLeft = r247InspectInlineAttachedOwner (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  4 6 providerComponent (licensedTrace r213PairPrefix) (MkBeginStep Refl) (licensedTrace r213PairLeftCore)
  (Fired {before = r213PairCut 7} {afterState = r213PairCut 8} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (OInsert 6 Root providerComponent) OInsertTag Refl)
  (MoreTransitions (Fired {before = r213PairCut 8} {afterState = r213PairCut 9} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (ORetire 6) ORetireTag Refl)
    (MoreTransitions (Fired {before = r213PairCut 9} {afterState = r213PairCut 10} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
      (ORemove 6) ORemoveTag Refl) NoTransitions))
  (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LBegin 0) LBeginTag Refl)
    (appendTransitions (licensedTrace r213PairRightCore) (licensedTrace r213PairRightTail)))
  Refl Refl (licensedAlignment (licensedAppend r213PairLeftCore r213PairLeftTail))
