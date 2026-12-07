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

||| Locate the selected life in the core that now ends in the actual release.
||| Its ordinal is strictly below the release's local prefix count.
export
0 locateEarlierNativeLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, source, target : SystemState name key value world error} -> {actor : name} ->
  {pre : Transitions first source} ->
  (releaseStep : Transition source target) -> (0 life : EarlierNativeLife actor pre) ->
  (action : Action name key value world error **
    (occurrence : LocatedActionOccurrence action (appendTransitions pre (MoreTransitions releaseStep NoTransitions)) **
      (isLifecycleAction action = True, actionOwner action = actor,
       LT (locatedActionOrdinal occurrence) (transitionCount pre))))
locateEarlierNativeLife {first} releaseStep (EarlierLifeHere {middle} step rest lifecycle owner) =
  (transitionAction step **
    (MkLocatedActionOccurrence first middle NoTransitions step
      (appendTransitions rest (MoreTransitions releaseStep NoTransitions)) Refl Refl **
        (lifecycle, owner, LTESucc LTEZero)))
locateEarlierNativeLife releaseStep (EarlierLifeThere step later) =
  case locateEarlierNativeLife releaseStep later of
    (action ** (MkLocatedActionOccurrence before afterState preLife lifeStep suffix actual split ** (lifecycle, owner, earlier))) =>
      (action ** (MkLocatedActionOccurrence before afterState (MoreTransitions step preLife) lifeStep suffix actual
        (cong (MoreTransitions step) split) ** (lifecycle, owner, LTESucc earlier)))

||| Reuse the exact release edge, dictionaries and provision evidence in
||| the newly selected region. Neither a word match nor a fresh execution
||| is used to identify the release.
export
0 assembleIntervalAtHistoryCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} -> {global : Transitions first finalState} ->
  (nameEq : DecEq name) -> (actor : name) -> (component : Component key value world error) ->
  (release : DGamma.L2R3Attached.AttachedRelease name key world error value nameEq actor global component) ->
  NativeHistoryCut name key world error value nameEq actor (beforeActionOccurrence (releaseOccurrence release)) ->
  (packet : NativePhaseInterval name key world error value nameEq actor component global
    (locatedActionOrdinal (releaseOccurrence release)) **
    (releasedChild (intervalRelease packet) = releasedChild release,
     actionBeforeState (releaseOccurrence (intervalRelease packet)) = actionBeforeState (releaseOccurrence release),
     actionAfterState (releaseOccurrence (intervalRelease packet)) = actionAfterState (releaseOccurrence release)))
assembleIntervalAtHistoryCut nameEq actor component
  (MkAttachedRelease child fiber (MkLocatedActionOccurrence source target pre step post actual globalSplit)
    found parent provision childKey rootKey)
  (MkNativeHistoryCut start outer inner prefixSplit owned life) =
  case locateEarlierNativeLife step life of
    (action ** (occurrence ** (lifecycle, owner, earlier))) =>
      (MkNativePhaseInterval start target outer (appendTransitions inner (MoreTransitions step NoTransitions)) post
        (trans (cong (appendTransitions outer) (appendTransitionsAssociative inner (MoreTransitions step NoTransitions) post))
          (trans (sym (appendTransitionsAssociative outer inner (MoreTransitions step post)))
            (trans (cong (\beforePart => appendTransitions beforePart (MoreTransitions step post)) prefixSplit) globalSplit)))
        (appendOwnedReleaseTrace (MoreTransitions step NoTransitions) owned
          (ExtendedChildRemoveStep step NoTransitions child fiber found parent actual ExtendedLifecycleEnd))
        action occurrence lifecycle owner
        (MkAttachedRelease child fiber (MkLocatedActionOccurrence source target inner step NoTransitions actual Refl)
          found parent provision childKey rootKey)
        earlier (packetPrefixShift inner step) Refl
        (trans (sym (releaseAppendCount outer inner)) (cong transitionCount prefixSplit)) **
        (Refl, Refl, Refl))

||| General inhabitant of the L2R17 research obligation: only an actual
||| AttachedRelease and its authentic event-history acceptance are inputs.
public export
0 nativeOwnedIntervalFromReleaseHistory : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  (nameEq : DecEq name) -> (actor : name) -> (component : Component key value world error) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  NativeOwnedIntervalFromReleaseHistoryObligation nameEq actor component trail
nativeOwnedIntervalFromReleaseHistory nameEq actor component trail release accepted =
  assembleIntervalAtHistoryCut nameEq actor component release
    (selectReleaseHistoryCut nameEq actor (beforeActionOccurrence (releaseOccurrence release))
      (locatedTransition (releaseOccurrence release)) (afterActionOccurrence (releaseOccurrence release))
      trail (actionOccurrenceDecomposition (releaseOccurrence release)) accepted)
