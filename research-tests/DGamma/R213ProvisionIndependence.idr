module DGamma.R213ProvisionIndependence

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213LocalRowMaps
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Empty *declaration*, not empty key type: capability confinement implies
||| a normalization result always clears its row, even on arbitrary origins.
public export
0 noOwnedValues : {key : Type} -> {value : key -> Type} ->
  (table : OwnedTable key value (MkCoeffectSpec [] UniqueNil)) ->
  ownedValues table = emptyContext
noOwnedValues (MkOwnedTable (MkCoeffectContext [] UniqueNil) sound) = Refl
noOwnedValues (MkOwnedTable (MkCoeffectContext (Bind selected observed :: rows) unique) sound) =
  case sound selected Here of _ impossible

||| The actual pre-Finish lookup distinguishes the idle iterator from the
||| still-unexecuted registration callback. A tag alone does not distinguish.
public export
ProvisionAdvanceRead : (nameEq : DecEq Nat) -> (actor : Nat) ->
  SystemState Nat ToyKey ToyValue ToyRuntime String -> Type
ProvisionAdvanceRead nameEq actor source =
  Either
    (lookupFiber @{nameEq} actor (registry source) =
      Just (setFiberLifecycle (freshFiber (MkComponent toyEmptySpec toyEmptySpec []) Root) (Reloading [] id EmptyView)))
    (lookupFiber @{nameEq} actor (registry source) =
      Just (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView)))

public export
ProvisionEdgeRead : {first, next : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transition first next -> Type
ProvisionEdgeRead {first} (Fired nameEq keyEq (LAdvance actor) tag checked) =
  (tag = LFinishTag, ProvisionAdvanceRead nameEq actor first)
ProvisionEdgeRead (Fired _ _ (LUnload _) _ _) = Void
ProvisionEdgeRead (Fired _ _ _ _ _) = Unit

||| Trace-local runtime class; no assumptions about states at arbitrary
||| application origins, and no association of action values to ordinals.
public export
data ProvisionRowReads : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  Transitions first last -> Type where
  ProvisionRowsEnd : {state : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    ProvisionRowReads (NoTransitions {state})
  ProvisionRowsStep : {first, next, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
    (head : Transition first next) -> (rest : Transitions next last) ->
    (0 observed : ProvisionEdgeRead head) -> ProvisionRowReads rest ->
    ProvisionRowReads (MoreTransitions head rest)

0 observedProvisionEdge : {first, last, before, afterState : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {trace : Transitions first last} -> (edge : Transition before afterState) ->
  ProvisionRowReads trace -> OccursIn edge trace -> ProvisionEdgeRead edge
observedProvisionEdge _ (ProvisionRowsStep head rest observed tail) OccursHere = observed
observedProvisionEdge edge (ProvisionRowsStep head rest observed tail) (OccursLater later) =
  observedProvisionEdge edge tail later

||| Common exact evaluator payload for a reachable registration-only stage.
||| The undo is the native yielded inverse (not an assumed identity map).
public export
record ProvisionStageSemantics
  {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String}
  {trace : Transitions first last} {actor : Nat}
  (stage : IteratorStage Nat ToyKey ToyRuntime String ToyValue actor trace) where
  constructor MkProvisionStageSemantics
  stageNameEq : DecEq Nat
  stageKeyEq : DecEq ToyKey
  0 stageEvaluates : (origin : EffectState Nat ToyKey ToyValue ToyRuntime) ->
    iteratorStageOutcome stage origin = Just (IteratorYielded
      (setEffectTable @{stageNameEq} actor emptyContext origin)
      (yieldedInverseEffectMap stageNameEq stageKeyEq actor toyEmptySpec id)
      (MkIteratorContinuation {deps = []} {provision = toyEmptySpec} []))
