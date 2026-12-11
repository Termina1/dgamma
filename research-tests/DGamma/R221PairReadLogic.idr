module DGamma.R221PairReadLogic

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213LocalRowMaps
import DGamma.R213ProvisionIndependence
import DGamma.R214PairRuntime
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the public read class at a Fired edge's own dictionaries, action and
||| actual before-state. The old AB-specific read fold is not used.
public export
0 R221PairEdgeRead : {before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transition before afterState -> Type
R221PairEdgeRead {before} (Fired nameEq keyEq action tag checked) =
  PairActionRead before nameEq keyEq action tag

||| Native read witnesses, one per actual edge; no law about an unknown
||| effect transformer is an input field.
public export
data R221PairReadSpine : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transitions first last -> Type where
  R221ReadEnd : {state : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    R221PairReadSpine (NoTransitions {state})
  R221ReadHead : {first, next, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    (edge : Transition first next) -> (rest : Transitions next last) ->
    (0 observed : R221PairEdgeRead edge) -> R221PairReadSpine rest ->
    R221PairReadSpine (MoreTransitions edge rest)

||| An actual generator supplies the native OccursIn index. Retrieve the
||| read at that exact transition, without inferring any equality of ordinals.
export
0 r221PairReadAt : {first, last, before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> (edge : Transition before afterState) ->
  R221PairReadSpine trace -> OccursIn edge trace -> R221PairEdgeRead edge
r221PairReadAt _ (R221ReadHead head rest observed tail) OccursHere = observed
r221PairReadAt edge (R221ReadHead head rest observed tail) (OccursLater later) =
  r221PairReadAt edge tail later

||| Supply each genuine exact before-Finish read to the public provision
||| stage inverter. Other supported native actions do not need a local read.
export
0 r221ProvisionReads : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> R221PairReadSpine trace -> ProvisionRowReads trace
r221ProvisionReads R221ReadEnd = ProvisionRowsEnd
r221ProvisionReads (R221ReadHead edge rest observed tail) =
  ProvisionRowsStep edge rest (forgetRead edge observed) (r221ProvisionReads tail)
  where
    0 forgetRead : {before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (edge : Transition before afterState) -> R221PairEdgeRead edge -> ProvisionEdgeRead edge
    forgetRead (Fired nameEq keyEq action tag checked) found = case found of
      PairInsert => ()
      PairRemove => ()
      PairRetire => ()
      PairBegin => ()
      PairFinish exact => (Refl, Right exact)

||| The actual forward runtime touches at most the owner's row. In the
||| Finish case compute from the observed singleton and empty declarations,
||| not from an assumed empty input row or a transported AB read.
export
0 r221PairNativeRow : (before : SystemState Nat ToyKey ToyValue ToyRuntime String) ->
  (nameEq : DecEq Nat) -> (keyEq : DecEq ToyKey) -> (action : Action Nat ToyKey ToyValue ToyRuntime String) ->
  (tag : RuleTag) -> PairActionRead before nameEq keyEq action tag ->
  TotalRowMap Nat ToyKey ToyRuntime ToyValue (actionOwner action)
    (traceGeneratorRuntimeMap (ActualForwardRuntime {actor = actionOwner action} before nameEq keyEq action tag))
r221PairNativeRow before nameEq keyEq _ _ PairInsert =
  totalRowCongruence (\origin => Refl) (totalRowWrite nameEq _ (const emptyContext))
r221PairNativeRow before nameEq keyEq _ _ PairRemove =
  totalRowCongruence (\origin => Refl) (totalRowWrite nameEq _ (const emptyContext))
r221PairNativeRow before nameEq keyEq _ _ PairRetire =
  totalRowCongruence (\origin => Refl) (totalRowIdentity _)
r221PairNativeRow before nameEq keyEq _ _ PairBegin =
  totalRowCongruence (\origin => Refl) (totalRowIdentity _)
r221PairNativeRow before nameEq keyEq (LAdvance actor) LFinishTag (PairFinish exact) =
  totalRowCongruence (clearAt actor exact) (totalRowWrite nameEq actor (const emptyContext))
  where
    0 clearAt : (selected : Nat) ->
      lookupFiber @{nameEq} selected (registry before) =
        Just (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView)) ->
      (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
      partialEffectMapFor nameEq keyEq (LAdvance selected) LFinishTag before origin =
      Just (setEffectTable @{nameEq} selected emptyContext origin)
    clearAt selected found (MkEffectState ambient tables) = rewrite found in
      rewrite noOwnedValues (restrictOwnedPreservingOrder @{keyEq} toyEmptySpec (tables selected)) in Refl
