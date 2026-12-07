module DGamma.L2R18ReleaseInterval

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R10PhaseScan
import DGamma.L2R12PacketContiguity
import DGamma.L2R17PhaseInterval
import DGamma.L2R18HistoryCut
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native concatenation counts transitions, without inspecting the actions
||| or changing their dictionaries.
export
0 releaseAppendCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalState : SystemState name key value world error} ->
  (pre : Transitions first middle) -> (post : Transitions middle finalState) ->
  transitionCount (appendTransitions pre post) = transitionCount pre + transitionCount post
releaseAppendCount NoTransitions post = Refl
releaseAppendCount (MoreTransitions step rest) post = cong S (releaseAppendCount rest post)

||| Append an independently checked native owned suffix. The source lookup
||| and child-parent evidence on every control remain indexed to its edge.
export
0 appendOwnedReleaseTrace : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {left : Transitions first middle} -> (right : Transitions middle finalState) ->
  (0 leftOwned : ActorLifecycleOnlyExtended nameEq actor left) ->
  (0 rightOwned : ActorLifecycleOnlyExtended nameEq actor right) ->
  ActorLifecycleOnlyExtended nameEq actor (appendTransitions left right)
appendOwnedReleaseTrace right ExtendedLifecycleEnd rightOwned = rightOwned
appendOwnedReleaseTrace right (ExtendedLifecycleStep step rest life owner later) rightOwned =
  ExtendedLifecycleStep step (appendTransitions rest right) life owner
    (appendOwnedReleaseTrace right later rightOwned)
appendOwnedReleaseTrace right (ExtendedYieldedRegistrationStep step rest yielded later) rightOwned =
  ExtendedYieldedRegistrationStep step (appendTransitions rest right) yielded
    (appendOwnedReleaseTrace right later rightOwned)
appendOwnedReleaseTrace right (ExtendedChildRetireStep step rest child fiber found parent actual later) rightOwned =
  ExtendedChildRetireStep step (appendTransitions rest right) child fiber found parent actual
    (appendOwnedReleaseTrace right later rightOwned)
appendOwnedReleaseTrace right (ExtendedChildRemoveStep step rest child fiber found parent actual later) rightOwned =
  ExtendedChildRemoveStep step (appendTransitions rest right) child fiber found parent actual
    (appendOwnedReleaseTrace right later rightOwned)
