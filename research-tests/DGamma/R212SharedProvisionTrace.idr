module DGamma.R212SharedProvisionTrace

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root4 has no callback, dependency or declared provision. Root0 uses the
||| existing R174 tagged parent, which licenses the ServiceA child1.
public export
r212BareActor : Component ToyKey ToyValue ToyRuntime String
r212BareActor = MkComponent toyEmptySpec toyEmptySpec []

||| The right actor finishes while still inside its core. The immediately
||| following ORemove releases ServiceA for a distinct forced root; that
||| root is retired and removed natively, leaving just the installed actors.
public export
r212PlannedAction : Nat -> Action Nat ToyKey ToyValue ToyRuntime String
r212PlannedAction 0 = OInsert 4 Root r212BareActor
r212PlannedAction 1 = OInsert 0 Root r174ProvisionParent
r212PlannedAction 2 = LBegin 4
r212PlannedAction 3 = LAdvance 4
r212PlannedAction 4 = LBegin 0
r212PlannedAction 5 = OInsert 1 (ChildOf 0) providerComponent
r212PlannedAction 6 = ORetire 1
r212PlannedAction 7 = LAdvance 0
r212PlannedAction 8 = ORemove 1
r212PlannedAction 9 = OInsert 2 Root providerComponent
r212PlannedAction 10 = ORetire 2
r212PlannedAction _ = ORemove 2

||| Native evaluator states, not guessed function-valued fibers. Fallback is
||| computational only: each of the twelve used slots has its own checked
||| positive application below, ruling out failure at every used slot.
public export
r212FixtureState : Nat -> SystemState Nat ToyKey ToyValue ToyRuntime String
r212FixtureState Z = MkSystemState (MkToyRuntime False False) emptyContext
r212FixtureState (S index) = follow (r212FixtureState index)
  where
    follow : SystemState Nat ToyKey ToyValue ToyRuntime String -> SystemState Nat ToyKey ToyValue ToyRuntime String
    follow before = case applyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r212PlannedAction index) before of
      Nothing => before
      Just (tag, afterState) => afterState

public export
r212PlannedTag : Nat -> RuleTag
r212PlannedTag 0 = OInsertTag
r212PlannedTag 1 = OInsertTag
r212PlannedTag 2 = LBeginTag
r212PlannedTag 3 = LFinishTag
r212PlannedTag 4 = LBeginTag
r212PlannedTag 5 = OInsertTag
r212PlannedTag 6 = ORetireTag
r212PlannedTag 7 = LFinishTag
r212PlannedTag 8 = ORemoveTag
r212PlannedTag 9 = OInsertTag
r212PlannedTag 10 = ORetireTag
r212PlannedTag _ = ORemoveTag

||| This is the actual checked evaluator at every used slot. Its target is
||| selected by the native evaluator, not by an equation between guessed
||| full fibers (in particular at the right yielding Finish).
public export
0 r212CheckedAt : (index : Fin 12) ->
  checkedApplyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search}
    (r212PlannedAction (finToNat index)) (r212FixtureState (finToNat index)) =
  Just (r212PlannedTag (finToNat index), r212FixtureState (S (finToNat index)))
r212CheckedAt FZ = Refl
r212CheckedAt (FS FZ) = Refl
r212CheckedAt (FS (FS FZ)) = Refl
r212CheckedAt (FS (FS (FS FZ))) = Refl
r212CheckedAt (FS (FS (FS (FS FZ)))) = Refl
r212CheckedAt (FS (FS (FS (FS (FS FZ))))) = Refl
r212CheckedAt (FS (FS (FS (FS (FS (FS FZ)))))) = Refl
r212CheckedAt (FS (FS (FS (FS (FS (FS (FS FZ))))))) = Refl
r212CheckedAt (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) = Refl
r212CheckedAt (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) = Refl
r212CheckedAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))))) = Refl
r212CheckedAt (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))))) = Refl

0 r212FinRoundTrip : {bound : Nat} -> (point : Nat) -> (0 fit : LT point bound) ->
  finToNat (natToFinLT point {prf = fit}) = point
r212FinRoundTrip Z (LTESucc fit) = Refl
r212FinRoundTrip (S point) (LTESucc fit) = cong S (r212FinRoundTrip point fit)

0 r212CheckedNat : (index : Nat) -> (0 fit : LT index 12) ->
  checkedApplyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search}
    (r212PlannedAction index) (r212FixtureState index) =
  Just (r212PlannedTag index, r212FixtureState (S index))
r212CheckedNat index fit = replace
  {p = \n => checkedApplyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search}
    (r212PlannedAction n) (r212FixtureState n) = Just (r212PlannedTag n, r212FixtureState (S n))}
  (r212FinRoundTrip index fit) (r212CheckedAt (natToFinLT index {prf = fit}))

public export
r212SegmentEnd : (start, width : Nat) -> Nat
r212SegmentEnd start Z = start
r212SegmentEnd start (S width) = r212SegmentEnd (S start) width

0 r212SegmentStartsBeforeEnd : (start, width : Nat) -> LTE start (r212SegmentEnd start width)
r212SegmentStartsBeforeEnd start Z = reflexive
r212SegmentStartsBeforeEnd start (S width) = lteSuccLeft (r212SegmentStartsBeforeEnd (S start) width)

||| Native alignment is constructed along the very same segment recursion as
||| the transitions. The segment can be named without evaluating the state
||| at its endpoint or requiring a second equality between checked fibers.
public export
0 r212AlignedSegment : (start, width : Nat) -> (0 fit : LTE (r212SegmentEnd start width) 12) ->
  (trace : Transitions (r212FixtureState start) (r212FixtureState (r212SegmentEnd start width)) **
    AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) trace)
r212AlignedSegment start Z fit = (NoTransitions ** AlignedEnd)
r212AlignedSegment start (S width) fit =
  case r212AlignedSegment (S start) width fit of
    (rest ** aligned) => build rest aligned (r212CheckedNat start (transitive (r212SegmentStartsBeforeEnd (S start) width) fit))
  where
    0 build : (rest : Transitions (r212FixtureState (S start)) (r212FixtureState (r212SegmentEnd (S start) width))) ->
      AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) rest ->
      (0 runs : checkedApplyAction @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search}
        (r212PlannedAction start) (r212FixtureState start) =
        Just (r212PlannedTag start, r212FixtureState (S start))) ->
      (trace : Transitions (r212FixtureState start) (r212FixtureState (r212SegmentEnd start (S width))) **
        AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) trace)
    build rest aligned runs =
      (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (r212PlannedAction start) (r212PlannedTag start) runs) rest **
        AlignedStep (r212PlannedAction start) (r212PlannedTag start) runs rest aligned)

public export
0 r212Segment : (start, width : Nat) -> (0 fit : LTE (r212SegmentEnd start width) 12) ->
  Transitions (r212FixtureState start) (r212FixtureState (r212SegmentEnd start width))
r212Segment start width fit = DPair.fst (r212AlignedSegment start width fit)

public export
0 r212FixtureTrace : Transitions (r212FixtureState 0) (r212FixtureState 12)
r212FixtureTrace = r212Segment 0 12 reflexive

public export
0 r212FixtureTotal : TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r212FixtureTrace
r212FixtureTotal = extract (checkTraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r212FixtureTrace) Refl
  where
    0 extract : (result : Maybe (TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r212FixtureTrace)) ->
      isJust result = True -> TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r212FixtureTrace
    extract Nothing passes = case passes of Refl impossible
    extract (Just totality) passes = totality

0 r212InsertionPosition : (selected, position : Nat) ->
  rawInsertionNameAt Nat ToyKey ToyRuntime String ToyValue position r212FixtureTrace = Just selected ->
  position = (ifThenElse (lte selected 2) (1 + 4 * selected) 0)
r212InsertionPosition selected Z observed = case observed of Refl => Refl
r212InsertionPosition selected (S Z) observed = case observed of Refl => Refl
r212InsertionPosition selected (S (S Z)) observed = case observed of Refl impossible
r212InsertionPosition selected (S (S (S Z))) observed = case observed of Refl impossible
r212InsertionPosition selected (S (S (S (S Z)))) observed = case observed of Refl impossible
r212InsertionPosition selected (S (S (S (S (S Z))))) observed = case observed of Refl => Refl
r212InsertionPosition selected (S (S (S (S (S (S Z)))))) observed = case observed of Refl impossible
r212InsertionPosition selected (S (S (S (S (S (S (S Z))))))) observed = case observed of Refl impossible
r212InsertionPosition selected (S (S (S (S (S (S (S (S Z)))))))) observed = case observed of Refl impossible
r212InsertionPosition selected (S (S (S (S (S (S (S (S (S Z))))))))) observed = case observed of Refl => Refl
r212InsertionPosition selected (S (S (S (S (S (S (S (S (S (S Z)))))))))) observed = case observed of Refl impossible
r212InsertionPosition selected (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) observed = case observed of Refl impossible
r212InsertionPosition selected (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))) observed = case observed of Refl impossible

public export
0 r212FixtureUnique : UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r212FixtureTrace
r212FixtureUnique = MkUniqueRawNameInsertions
  {name = Nat} {key = ToyKey} {world = ToyRuntime} {error = String} {value = ToyValue}
  {nameEq = the (DecEq Nat) %search} {keyEq = the (DecEq ToyKey) %search}
  {initial = r212FixtureState 0} {finalState = r212FixtureState 12} {trace = r212FixtureTrace} (\selected, leftParent, rightParent, leftComponent, rightComponent, left, right =>
  trans (r212InsertionPosition selected (locatedActionOrdinal left)
    (rawInsertionNameAtLocated Nat ToyKey ToyRuntime String ToyValue r212FixtureTrace selected leftParent leftComponent left))
    (sym (r212InsertionPosition selected (locatedActionOrdinal right)
      (rawInsertionNameAtLocated Nat ToyKey ToyRuntime String ToyValue r212FixtureTrace selected rightParent rightComponent right))))

||| The actual installed iterator in the checked parent licenses the child
||| by the existing rank/catalog protocol, before the child is inserted.
public export
0 r212SourceYield : ParentRegistrationYield r174ProvisionProtocol (the (DecEq Nat) %search) 0 providerComponent (r212FixtureState 5)
r212SourceYield = MkParentRegistrationYield
  (setFiberLifecycle (freshFiber r174ProvisionParent Root) (Reloading [r174ProvisionParentStep] id EmptyView))
  Refl r174ProvisionParentStep [] id EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl

public export
0 r212EdgeAt : (index : Fin 12) ->
  Transition (r212FixtureState (finToNat index)) (r212FixtureState (S (finToNat index)))
r212EdgeAt index = Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r212PlannedAction (finToNat index)) (r212PlannedTag (finToNat index)) (r212CheckedAt index)
