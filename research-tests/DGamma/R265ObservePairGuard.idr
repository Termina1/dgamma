module DGamma.R265ObservePairGuard

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R259EarlyView
import DGamma.R265EarlyAtReachedHead
import DGamma.R265GuardFailure
import DGamma.R265PairAligned
import DGamma.R265PairPermit
import DGamma.R265PermitWhenEarly
import DGamma.R265PostFinishCell
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the native checked early verdict before deciding whether the
||| next reached pair is licensed. A failure is indexed by this edge only.
public export
0 r265ObservePairGuard : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {before, next : SystemState name key value world error} -> {old : Transition before next} ->
  R265PostFinishCell nameEq keyEq owner old ->
  (view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) (transitionAction old)) ->
  Either (R265GuardFailure nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet))) (suffixHead view))
    (R265PairPermit nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet))) (suffixHead view))
r265ObservePairGuard {nameEq} {keyEq} {root} {owner} {component} packet role view =
  case r265EarlyAtReachedHead packet view of
    R259EarlyMissing absent => Left (R265EarlyMissing absent)
    R259EarlyChanged actual end changed differs => Left (R265EarlyTagChanged actual end changed differs)
    R259EarlyAgrees end checked => r265PermitWhenEarly nameEq keyEq root owner component
      (actionBeforeState (actualOccurrence (rootSite packet))) (actionAfterState (actualOccurrence (rootSite packet))) (suffixNext view)
      (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view) (r265PairAligned packet view)
      (locatedAction (actualOccurrence (rootSite packet))) role (suffixAction view) (MkCheckedEarlyApplication end checked)
