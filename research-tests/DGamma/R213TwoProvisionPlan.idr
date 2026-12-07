module DGamma.R213TwoProvisionPlan

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Explicit small registry cuts for both release episodes on one source.
||| These are computed via the registry operations used by native rules, to
||| avoid retrying a long inflationary equality of evaluator states. The
||| segment producers separately verify every actual checked edge at its cut.
public export
r213PairCut : Nat -> SystemState Nat ToyKey ToyValue ToyRuntime String
r213PairCut position = MkSystemState (MkToyRuntime False False) (at position)
  where
    insert : Nat -> Fiber Nat ToyKey ToyValue ToyRuntime String ->
      Registry Nat ToyKey ToyValue ToyRuntime String -> Registry Nat ToyKey ToyValue ToyRuntime String
    insert actor fiber fibers = case setFresh @{the (DecEq Nat) %search} actor fiber fibers of
      Nothing => fibers
      Just applied => coeffectAfter applied
    edit : Nat -> Fiber Nat ToyKey ToyValue ToyRuntime String ->
      Registry Nat ToyKey ToyValue ToyRuntime String -> Registry Nat ToyKey ToyValue ToyRuntime String
    edit = replaceBinding @{the (DecEq Nat) %search}
    erase : Nat -> Registry Nat ToyKey ToyValue ToyRuntime String -> Registry Nat ToyKey ToyValue ToyRuntime String
    erase = deleteBinding @{the (DecEq Nat) %search}
    root : Fiber Nat ToyKey ToyValue ToyRuntime String
    root = freshFiber r174ProvisionParent Root
    begun : Fiber Nat ToyKey ToyValue ToyRuntime String
    begun = setFiberLifecycle root (Reloading [r174ProvisionParentStep] id EmptyView)
    finished : Fiber Nat ToyKey ToyValue ToyRuntime String
    finished = setFiberRuntime root
      (restrictOwnedPreservingOrder @{the (DecEq ToyKey) %search} toyEmptySpec emptyContext)
      (Active (pushLocalUndo @{the (DecEq ToyKey) %search} toyEmptySpec id id) EmptyView)
    episode : (owner, child, forced : Nat) -> Registry Nat ToyKey ToyValue ToyRuntime String ->
      Nat -> Registry Nat ToyKey ToyValue ToyRuntime String
    episode owner child forced source position = choose position
      where
        childFiber : Fiber Nat ToyKey ToyValue ToyRuntime String
        childFiber = freshFiber providerComponent (ChildOf owner)
        forcedFiber : Fiber Nat ToyKey ToyValue ToyRuntime String
        forcedFiber = freshFiber providerComponent Root
        opening : Registry Nat ToyKey ToyValue ToyRuntime String
        opening = edit owner begun source
        born : Registry Nat ToyKey ToyValue ToyRuntime String
        born = insert child childFiber opening
        retiring : Registry Nat ToyKey ToyValue ToyRuntime String
        retiring = edit child (retireFiber childFiber) born
        active : Registry Nat ToyKey ToyValue ToyRuntime String
        active = edit owner finished retiring
        released : Registry Nat ToyKey ToyValue ToyRuntime String
        released = erase child active
        laterRoot : Registry Nat ToyKey ToyValue ToyRuntime String
        laterRoot = insert forced forcedFiber released
        laterRetire : Registry Nat ToyKey ToyValue ToyRuntime String
        laterRetire = edit forced (retireFiber forcedFiber) laterRoot
        choose : Nat -> Registry Nat ToyKey ToyValue ToyRuntime String
        choose 0 = source
        choose 1 = opening
        choose 2 = born
        choose 3 = retiring
        choose 4 = active
        choose 5 = released
        choose 6 = laterRoot
        choose 7 = laterRetire
        choose _ = erase forced laterRetire
    firstRoot : Registry Nat ToyKey ToyValue ToyRuntime String
    firstRoot = insert 4 root emptyContext
    bothRoots : Registry Nat ToyKey ToyValue ToyRuntime String
    bothRoots = insert 0 root firstRoot
    at : Nat -> Registry Nat ToyKey ToyValue ToyRuntime String
    at 0 = emptyContext
    at 1 = firstRoot
    at (S (S offset)) =
      if offset <= 8 then episode 4 5 6 bothRoots offset
      else episode 0 1 2 (episode 4 5 6 bothRoots 8) (minus offset 8)

public export
0 r213PairPrefix : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213PairCut 0) (r213PairCut 2)
r213PairPrefix =
  LicensedHead {next = r213PairCut 1} (OInsert 4 Root r174ProvisionParent) OInsertTag Refl (0 ** Refl)
    (LicensedHead {next = r213PairCut 2} (OInsert 0 Root r174ProvisionParent) OInsertTag Refl (0 ** Refl) LicensedEnd)

public export
0 r213PairLeftCore : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213PairCut 3) (r213PairCut 7)
r213PairLeftCore =
  LicensedHead {next = r213PairCut 4} (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl (r213YieldAt 4 (r213PairCut 3) Refl)
    (LicensedHead {next = r213PairCut 5} (ORetire 5) ORetireTag Refl ()
      (LicensedHead {next = r213PairCut 6} (LAdvance 4) LFinishTag Refl ()
        (LicensedHead {next = r213PairCut 7} (ORemove 5) ORemoveTag Refl () LicensedEnd)))

public export
0 r213PairLeftTail : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213PairCut 7) (r213PairCut 10)
r213PairLeftTail =
  LicensedHead {next = r213PairCut 8} (OInsert 6 Root providerComponent) OInsertTag Refl (1 ** Refl)
    (LicensedHead {next = r213PairCut 9} (ORetire 6) ORetireTag Refl ()
      (LicensedHead {next = r213PairCut 10} (ORemove 6) ORemoveTag Refl () LicensedEnd))

public export
0 r213PairRightCore : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213PairCut 11) (r213PairCut 15)
r213PairRightCore =
  LicensedHead {next = r213PairCut 12} (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl (r213YieldAt 0 (r213PairCut 11) Refl)
    (LicensedHead {next = r213PairCut 13} (ORetire 1) ORetireTag Refl ()
      (LicensedHead {next = r213PairCut 14} (LAdvance 0) LFinishTag Refl ()
        (LicensedHead {next = r213PairCut 15} (ORemove 1) ORemoveTag Refl () LicensedEnd)))

public export
0 r213PairRightTail : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213PairCut 15) (r213PairCut 18)
r213PairRightTail =
  LicensedHead {next = r213PairCut 16} (OInsert 2 Root providerComponent) OInsertTag Refl (1 ** Refl)
    (LicensedHead {next = r213PairCut 17} (ORetire 2) ORetireTag Refl ()
      (LicensedHead {next = r213PairCut 18} (ORemove 2) ORemoveTag Refl () LicensedEnd))

public export
0 r213PairPlan : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213PairCut 0) (r213PairCut 18)
r213PairPlan = licensedAppend r213PairPrefix
  (LicensedHead {next = r213PairCut 3} (LBegin 4) LBeginTag Refl ()
    (licensedAppend r213PairLeftCore (licensedAppend r213PairLeftTail
      (LicensedHead {next = r213PairCut 11} (LBegin 0) LBeginTag Refl ()
        (licensedAppend r213PairRightCore r213PairRightTail)))))

||| Both genuine child yields are licensed, and both actual future native
||| words satisfy the retirement/recovery condition simultaneously.
public export
0 r213PairDiscipline : RegistrationDiscipline r174ProvisionProtocol (the (DecEq Nat) %search) (licensedTrace r213PairPlan)
r213PairDiscipline = checkedLicensedDiscipline r213PairPlan Refl
