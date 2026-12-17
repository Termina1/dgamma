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

||| Real release of the generated child supplies both nonempty ServiceA
||| declarations at the first forced insertion. Its own controls consume
||| the just-introduced historical root, not an earlier unrelated root.
public export
0 r213PairLeftGrammar :
  (ActorLifecycleCore (the (DecEq Nat) %search) 4 (licensedTrace r213PairLeftCore),
   OrderedForcedRootBundle (the (DecEq Nat) %search) 4 (licensedTrace r213PairLeftCore) [] (licensedTrace r213PairLeftTail))
r213PairLeftGrammar =
  (CoreYieldedRegistrationStep _ _ Refl
    (CoreChildRetireStep _ _ 5 (freshFiber providerComponent (ChildOf 4)) Refl Refl Refl
      (CoreLifecycleStep _ _ Refl Refl
        (CoreChildRemoveStep _ _ 5 (retireFiber (freshFiber providerComponent (ChildOf 4))) Refl Refl Refl CoreLifecycleEnd))),
   ForcedBundleInsert 6 providerComponent _ _ Refl (KeyReleased release)
     (ForcedBundleRetire 6 (freshFiber providerComponent Root) _ _ Here Refl Refl Refl
       (ForcedBundleRemove 6 (retireFiber (freshFiber providerComponent Root)) _ _ Here Refl Refl Refl ForcedBundleEnd)))
  where
    0 release : AttachedRelease Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) 4 (licensedTrace r213PairLeftCore) providerComponent
    release = MkAttachedRelease 5 (retireFiber (freshFiber providerComponent (ChildOf 4)))
      (MkLocatedActionOccurrence (r213PairCut 6) (r213PairCut 7)
        (MoreTransitions (Fired {before = r213PairCut 3} {afterState = r213PairCut 4} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (OInsert 5 (ChildOf 4) providerComponent) OInsertTag Refl) (MoreTransitions (Fired {before = r213PairCut 4} {afterState = r213PairCut 5} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORetire 5) ORetireTag Refl) (MoreTransitions (Fired {before = r213PairCut 5} {afterState = r213PairCut 6} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LAdvance 4) LFinishTag Refl) NoTransitions))) (Fired {before = r213PairCut 6} {afterState = r213PairCut 7} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORemove 5) ORemoveTag Refl) NoTransitions Refl Refl)
      Refl Refl ServiceA Here Here

||| Real release of the generated child supplies both nonempty ServiceA
||| declarations at the first forced insertion. Its own controls consume
||| the just-introduced historical root, not an earlier unrelated root.
public export
0 r213PairRightGrammar :
  (ActorLifecycleCore (the (DecEq Nat) %search) 0 (licensedTrace r213PairRightCore),
   OrderedForcedRootBundle (the (DecEq Nat) %search) 0 (licensedTrace r213PairRightCore) [] (licensedTrace r213PairRightTail))
r213PairRightGrammar =
  (CoreYieldedRegistrationStep _ _ Refl
    (CoreChildRetireStep _ _ 1 (freshFiber providerComponent (ChildOf 0)) Refl Refl Refl
      (CoreLifecycleStep _ _ Refl Refl
        (CoreChildRemoveStep _ _ 1 (retireFiber (freshFiber providerComponent (ChildOf 0))) Refl Refl Refl CoreLifecycleEnd))),
   ForcedBundleInsert 2 providerComponent _ _ Refl (KeyReleased release)
     (ForcedBundleRetire 2 (freshFiber providerComponent Root) _ _ Here Refl Refl Refl
       (ForcedBundleRemove 2 (retireFiber (freshFiber providerComponent Root)) _ _ Here Refl Refl Refl ForcedBundleEnd)))
  where
    0 release : AttachedRelease Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) 0 (licensedTrace r213PairRightCore) providerComponent
    release = MkAttachedRelease 1 (retireFiber (freshFiber providerComponent (ChildOf 0)))
      (MkLocatedActionOccurrence (r213PairCut 14) (r213PairCut 15)
        (MoreTransitions (Fired {before = r213PairCut 11} {afterState = r213PairCut 12} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl) (MoreTransitions (Fired {before = r213PairCut 12} {afterState = r213PairCut 13} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORetire 1) ORetireTag Refl) (MoreTransitions (Fired {before = r213PairCut 13} {afterState = r213PairCut 14} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LAdvance 0) LFinishTag Refl) NoTransitions))) (Fired {before = r213PairCut 14} {afterState = r213PairCut 15} (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORemove 1) ORemoveTag Refl) NoTransitions Refl Refl)
      Refl Refl ServiceA Here Here
