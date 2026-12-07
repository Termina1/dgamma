module DGamma.R213ProvisionSource

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| False: a bare left actor and an attached right actor. True: the left
||| actor also really yields and retires a child, releases ServiceA, admits
||| its own forced root, and removes that root before the right block opens.
||| These are two prospective words: only licensed native spines certify them.
public export
r213Word : Bool -> List (Action Nat ToyKey ToyValue ToyRuntime String, RuleTag)
r213Word both =
  [(OInsert 4 Root (if both then r174ProvisionParent else MkComponent toyEmptySpec toyEmptySpec []), OInsertTag),
   (OInsert 0 Root r174ProvisionParent, OInsertTag)] ++
  (if both then
    [(LBegin 4, LBeginTag), (OInsert 5 (ChildOf 4) providerComponent, OInsertTag),
     (ORetire 5, ORetireTag), (LAdvance 4, LFinishTag), (ORemove 5, ORemoveTag),
     (OInsert 6 Root providerComponent, OInsertTag), (ORetire 6, ORetireTag), (ORemove 6, ORemoveTag)]
   else [(LBegin 4, LBeginTag), (LAdvance 4, LFinishTag)]) ++
  [(LBegin 0, LBeginTag), (OInsert 1 (ChildOf 0) providerComponent, OInsertTag),
   (ORetire 1, ORetireTag), (LAdvance 0, LFinishTag), (ORemove 1, ORemoveTag),
   (OInsert 2 Root providerComponent, OInsertTag), (ORetire 2, ORetireTag), (ORemove 2, ORemoveTag)]

||| The state is computed from the actual evaluator, not a guessed record.
||| Failed/fallen-off words merely stop computation; every used head of a
||| licensed plan separately proves positive checked application.
public export
r213Cut : Bool -> Nat -> SystemState Nat ToyKey ToyValue ToyRuntime String
r213Cut both position = run position (r213Word both) (MkSystemState (MkToyRuntime False False) emptyContext)
  where
    run : Nat -> List (Action Nat ToyKey ToyValue ToyRuntime String, RuleTag) ->
      SystemState Nat ToyKey ToyValue ToyRuntime String ->
      SystemState Nat ToyKey ToyValue ToyRuntime String
    run Z word state = state
    run (S left) [] state = state
    run (S left) ((action, tag) :: rest) state =
      case applyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} action state of
        Nothing => state
        Just (_, next) => run left rest next

public export
0 r213Prefix : (both : Bool) ->
  LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (r213Cut both 0) (r213Cut both 2)
r213Prefix False =
  LicensedHead {next = r213Cut False 1} (OInsert 4 Root (MkComponent toyEmptySpec toyEmptySpec [])) OInsertTag Refl (1 ** Refl)
    (LicensedHead (OInsert 0 Root r174ProvisionParent) OInsertTag Refl (0 ** Refl) LicensedEnd)
r213Prefix True =
  LicensedHead {next = r213Cut True 1} (OInsert 4 Root r174ProvisionParent) OInsertTag Refl (0 ** Refl)
    (LicensedHead (OInsert 0 Root r174ProvisionParent) OInsertTag Refl (0 ** Refl) LicensedEnd)

||| The observed iterator is still the singleton registration program at
||| child allocation, and will be executed at the subsequent Finish.
public export
0 r213YieldAt : (parent : Nat) -> (source : SystemState Nat ToyKey ToyValue ToyRuntime String) ->
  lookupFiber @{the (DecEq Nat) %search} parent (registry source) =
    Just (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView)) ->
  ParentRegistrationYield r174ProvisionProtocol (the (DecEq Nat) %search) parent providerComponent source
r213YieldAt parent source found = MkParentRegistrationYield
  (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView))
  found r174ProvisionParentStep [] id EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl

public export
0 r213OneLeft : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213Cut False 2) (r213Cut False 4)
r213OneLeft = LicensedHead {next = r213Cut False 3} (LBegin 4) LBeginTag Refl ()
  (LicensedHead (LAdvance 4) LFinishTag Refl () LicensedEnd)

||| Between opening and release, the native sequence includes a yielded
||| child, its explicit retirement, and the parent's successful Finish.
public export
0 r213OneRightCore : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213Cut False 5) (r213Cut False 9)
r213OneRightCore = LicensedHead {next = r213Cut False 6} (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl
  (r213YieldAt 0 (r213Cut False 5) Refl)
  (LicensedHead {next = r213Cut False 7} (ORetire 1) ORetireTag Refl ()
    (LicensedHead {next = r213Cut False 8} (LAdvance 0) LFinishTag Refl ()
      (LicensedHead (ORemove 1) ORemoveTag Refl () LicensedEnd)))
