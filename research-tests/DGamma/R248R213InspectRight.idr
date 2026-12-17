module DGamma.R248R213InspectRight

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

||| Inspect owner 0 on the authentic original R213 tape, not the old
||| block or its hand-constructed attachment grammar.
public export
0 r248R213InspectRight : Maybe (LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 (licensedTrace r213PairPlan))
r248R213InspectRight = r247InspectInlineAttachedOwner (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  0 2 providerComponent
  (licensedTrace (licensedAppend r213PairPrefix
    (LicensedHead {next = r213PairCut 3} (LBegin 4) LBeginTag Refl ()
      (licensedAppend r213PairLeftCore r213PairLeftTail))))
  (MkBeginStep Refl) (licensedTrace r213PairRightCore)
  (Fired {before = r213PairCut 15} {afterState = r213PairCut 16} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (OInsert 2 Root providerComponent) OInsertTag Refl)
  (MoreTransitions (Fired {before = r213PairCut 16} {afterState = r213PairCut 17} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (ORetire 2) ORetireTag Refl)
    (MoreTransitions (Fired {before = r213PairCut 17} {afterState = r213PairCut 18} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
      (ORemove 2) ORemoveTag Refl) NoTransitions))
  NoTransitions Refl Refl (licensedAlignment (licensedAppend r213PairRightCore r213PairRightTail))
