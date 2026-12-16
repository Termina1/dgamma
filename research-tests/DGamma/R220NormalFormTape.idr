module DGamma.R220NormalFormTape

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.Core
import DGamma.Unified
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R174O17ProvisionProtocol
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

private
PairRegistry : Type
PairRegistry = Registry Nat ToyKey ToyValue ToyRuntime String

private
PairFiber : Type
PairFiber = Fiber Nat ToyKey ToyValue ToyRuntime String

private
state : PairRegistry -> PairState
state = MkSystemState (MkToyRuntime False False)

private
insert : Nat -> PairFiber -> PairRegistry -> PairRegistry
insert n fiber rows = case setFresh @{pairNames} n fiber rows of
  Nothing => rows
  Just applied => coeffectAfter applied

private
replaceAt : Nat -> PairFiber -> PairRegistry -> PairRegistry
replaceAt = replaceBinding @{pairNames}

private
erase : Nat -> PairRegistry -> PairRegistry
erase = deleteBinding @{pairNames}

private
transientRoot : PairFiber
transientRoot = freshFiber providerComponent Root

private
initialRows : PairRegistry
initialRows = registry (r213PairCut 2)

private
rootBorn : Nat -> PairRegistry
rootBorn n = insert n transientRoot initialRows

private
rootRetired : Nat -> PairRegistry
rootRetired n = replaceAt n (retireFiber transientRoot) (rootBorn n)

private
parent : PairFiber
parent = freshFiber r174ProvisionParent Root

private
reloading : PairFiber
reloading = setFiberLifecycle parent (Reloading [r174ProvisionParentStep] id EmptyView)

private
active : PairFiber
active = setFiberRuntime parent (restrictOwnedPreservingOrder @{pairKeys} toyEmptySpec emptyContext)
  (Active (pushLocalUndo @{pairKeys} toyEmptySpec id id) EmptyView)

private
openParent : Nat -> PairRegistry -> PairRegistry
openParent n = replaceAt n reloading

private
childOf : Nat -> PairFiber
childOf n = freshFiber providerComponent (ChildOf n)

private
childBorn : Nat -> Nat -> PairRegistry -> PairRegistry
childBorn p n rows = insert n (childOf p) (openParent p rows)

private
childRetired : Nat -> Nat -> PairRegistry -> PairRegistry
childRetired p n rows = replaceAt n (retireFiber (childOf p)) (childBorn p n rows)

private
childReleased : Nat -> Nat -> PairRegistry -> PairRegistry
childReleased p n rows = erase n (childRetired p n rows)

private
finishedFirst : PairRegistry
finishedFirst = replaceAt 4 active (childReleased 4 5 initialRows)

private
0 root6 : LicensedActions r174ProvisionProtocol pairNames pairKeys (r213PairCut 2) (r213PairCut 2)
root6 = LicensedHead {next = state (rootBorn 6)} (OInsert 6 Root providerComponent) OInsertTag Refl (1 ** Refl)
  (LicensedHead {next = state (rootRetired 6)} (ORetire 6) ORetireTag Refl ()
    (LicensedHead (ORemove 6) ORemoveTag Refl () LicensedEnd))

private
0 root2 : LicensedActions r174ProvisionProtocol pairNames pairKeys (r213PairCut 2) (r213PairCut 2)
root2 = LicensedHead {next = state (rootBorn 2)} (OInsert 2 Root providerComponent) OInsertTag Refl (1 ** Refl)
  (LicensedHead {next = state (rootRetired 2)} (ORetire 2) ORetireTag Refl ()
    (LicensedHead (ORemove 2) ORemoveTag Refl () LicensedEnd))

private
0 activate4 : LicensedActions r174ProvisionProtocol pairNames pairKeys (r213PairCut 2) (state finishedFirst)
activate4 = LicensedHead {next = state (openParent 4 initialRows)} (LBegin 4) LBeginTag Refl ()
  (LicensedHead {next = state (childBorn 4 5 initialRows)} (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl
    (r213YieldAt 4 (state (openParent 4 initialRows)) Refl)
    (LicensedHead {next = state (childRetired 4 5 initialRows)} (ORetire 5) ORetireTag Refl ()
      (LicensedHead {next = state (childReleased 4 5 initialRows)} (ORemove 5) ORemoveTag Refl ()
        (LicensedHead (LAdvance 4) LFinishTag Refl () LicensedEnd))))

private
0 activate0 : LicensedActions r174ProvisionProtocol pairNames pairKeys (state finishedFirst) (r213PairCut 18)
activate0 = LicensedHead {next = state (openParent 0 finishedFirst)} (LBegin 0) LBeginTag Refl ()
  (LicensedHead {next = state (childBorn 0 1 finishedFirst)} (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl
    (r213YieldAt 0 (state (openParent 0 finishedFirst)) Refl)
    (LicensedHead {next = state (childRetired 0 1 finishedFirst)} (ORetire 1) ORetireTag Refl ()
      (LicensedHead {next = state (childReleased 0 1 finishedFirst)} (ORemove 1) ORemoveTag Refl ()
        (LicensedHead (LAdvance 0) LFinishTag Refl () LicensedEnd))))

||| The two root reservations really loop at the common two-root cut. The
||| generated registrations and their retire/remove controls still occur
||| *inside* their respective checked Reloading intervals, not before Begin.
||| No endpoint equality is inferred merely from lists: the reached state
||| is exactly the indexed original AB endpoint.
public export
0 licensedPairNormalPlan : LicensedActions r174ProvisionProtocol pairNames pairKeys (r213PairCut 0) (r213PairCut 18)
licensedPairNormalPlan = licensedAppend r213PairPrefix (licensedAppend root6 (licensedAppend root2
  (licensedAppend activate4 activate0)))

public export
pairNormalActions : List PairAction
pairNormalActions =
  [ OInsert 4 Root r174ProvisionParent, OInsert 0 Root r174ProvisionParent
  , OInsert 6 Root providerComponent, ORetire 6, ORemove 6
  , OInsert 2 Root providerComponent, ORetire 2, ORemove 2
  , LBegin 4, OInsert 5 (ChildOf 4) providerComponent, ORetire 5, ORemove 5, LAdvance 4
  , LBegin 0, OInsert 1 (ChildOf 0) providerComponent, ORetire 1, ORemove 1, LAdvance 0
  ]

private
0 planActions : {0 start, end : PairState} -> LicensedActions r174ProvisionProtocol pairNames pairKeys start end -> List PairAction
planActions LicensedEnd = []
planActions (LicensedHead action _ _ _ rest) = action :: planActions rest

private
0 planCanonical : {0 start, end : PairState} -> (plan : LicensedActions r174ProvisionProtocol pairNames pairKeys start end) ->
  CanonicalWord pairNames pairKeys (planActions plan) (licensedTrace plan)
planCanonical LicensedEnd = WordEnd
planCanonical (LicensedHead action tag fires _ rest) = WordStep action tag fires (licensedTrace rest) (planCanonical rest)

||| The canonical-word witness is projected at the plan producer, so no
||| module has to elaborate a second evaluator run to authenticate its list.
export
0 licensedPairPlanWord : CanonicalWord pairNames pairKeys pairNormalActions (licensedTrace licensedPairNormalPlan)
licensedPairPlanWord = planCanonical licensedPairNormalPlan
