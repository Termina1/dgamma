module DGamma.L2R18NativePassage

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6Iteration
import DGamma.L2R10PhaseScan
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual adjacent crossing: the whole traces split at a SHARED native
||| prefix and contain both orders of the pair at indexed states. A suffix
||| word is supplementary; it cannot manufacture either indexed split.
||| No measure-decrease, all-phase or end-equivalence field is assumed here.
public export
record NativeRootPassage
  (name, key, world, error : Type) (value : key -> Type)
  {initial, oldFinal, newFinal : SystemState name key value world error}
  (oldTrace : Transitions initial oldFinal) (newTrace : Transitions initial newFinal) where
  constructor MkNativeRootPassage
  passageRoot : name
  passageComponent : Component key value world error
  passageCrossed : Action name key value world error
  passageSource : SystemState name key value world error
  passageOldMiddle : SystemState name key value world error
  passageOldLocalEnd : SystemState name key value world error
  passageNewMiddle : SystemState name key value world error
  passageNewLocalEnd : SystemState name key value world error
  passagePrefix : Transitions initial passageSource
  passageOldCross : Transition passageSource passageOldMiddle
  passageOldRoot : Transition passageOldMiddle passageOldLocalEnd
  passageNewRoot : Transition passageSource passageNewMiddle
  passageNewCross : Transition passageNewMiddle passageNewLocalEnd
  passageOldTail : Transitions passageOldLocalEnd oldFinal
  passageNewTail : Transitions passageNewLocalEnd newFinal
  passageOldTailTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value passageOldTail
  passageNewTailTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value passageNewTail
  0 passageOldCrossAction : transitionAction passageOldCross = passageCrossed
  0 passageNewCrossAction : transitionAction passageNewCross = passageCrossed
  0 passageOldRootAction : transitionAction passageOldRoot = OInsert passageRoot Root passageComponent
  0 passageNewRootAction : transitionAction passageNewRoot = OInsert passageRoot Root passageComponent
  0 passageOldSplit : appendTransitions passagePrefix
    (MoreTransitions passageOldCross (MoreTransitions passageOldRoot passageOldTail)) = oldTrace
  0 passageNewSplit : appendTransitions passagePrefix
    (MoreTransitions passageNewRoot (MoreTransitions passageNewCross passageNewTail)) = newTrace
  0 passageTailWord : nativeActionWord passageOldTailTrail = nativeActionWord passageNewTailTrail

||| A root input cannot belong to an actor core. Retire and Remove use
||| the root witness's lookup equation at the actual checked source.
export
0 rootInputHasNoPhaseOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (step : Transition before afterState) ->
  RootOrchestrationStep nameEq step ->
  phaseActionOwner nameEq before (transitionAction step) = Nothing
rootInputHasNoPhaseOwner nameEq step (RootInsertStep actual) = rewrite actual in Refl
rootInputHasNoPhaseOwner nameEq step (RootRetireStep fiber found parent actual) =
  rewrite actual in rewrite found in cong phaseParentOwner parent
rootInputHasNoPhaseOwner nameEq step (RootRemoveStep fiber found parent actual) =
  rewrite actual in rewrite found in cong phaseParentOwner parent

||| Prefix the same source-classified, external-input-free core on both
||| sides. Its owner events, not a global orchestration equality, justify
||| each of the skipped native edges.
export
0 prefixOwnedPreservesExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, source, oldFinal, newFinal : SystemState name key value world error} ->
  {pre : Transitions initial source} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 owned : All (\event => fst event = Just actor) (phaseEvents nameEq trail)) ->
  (oldAfter : Transitions source oldFinal) -> (newAfter : Transitions source newFinal) ->
  SameExternalOrchestration nameEq oldAfter newAfter ->
  SameExternalOrchestration nameEq (appendTransitions pre oldAfter) (appendTransitions pre newAfter)
prefixOwnedPreservesExternal nameEq actor (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) owned oldAfter newAfter same = same
prefixOwnedPreservesExternal nameEq actor
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later)
  (owner :: tailOwned) oldAfter newAfter same =
  SkipLeftInternal (Fired ne ke action tag checked) (appendTransitions rest oldAfter)
    (\root => absurd (trans (sym (rootInputHasNoPhaseOwner nameEq (Fired ne ke action tag checked) root)) owner))
    (SkipRightInternal (Fired ne ke action tag checked) (appendTransitions rest newAfter)
      (\root => absurd (trans (sym (rootInputHasNoPhaseOwner nameEq (Fired ne ke action tag checked) root)) owner))
      (prefixOwnedPreservesExternal nameEq actor later tailOwned oldAfter newAfter same))

||| Derive whole external order for this local passage. The supplied tail
||| relation is strictly after the pair, and neither crossed edge is assumed
||| internal: each has its own source-aware actor observation.
export
0 nativePassageExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, oldFinal, newFinal : SystemState name key value world error} ->
  {oldTrace : Transitions initial oldFinal} -> {newTrace : Transitions initial newFinal} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (passage : NativeRootPassage name key world error value oldTrace newTrace) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (passagePrefix passage)) ->
  (0 owned : All (\event => fst event = Just actor) (phaseEvents nameEq trail)) ->
  (0 oldOwner : phaseActionOwner nameEq (passageSource passage) (transitionAction (passageOldCross passage)) = Just actor) ->
  (0 newOwner : phaseActionOwner nameEq (passageNewMiddle passage) (transitionAction (passageNewCross passage)) = Just actor) ->
  (0 sameTail : SameExternalOrchestration nameEq (passageOldTail passage) (passageNewTail passage)) ->
  SameExternalOrchestration nameEq oldTrace newTrace
nativePassageExternal nameEq actor passage trail owned oldOwner newOwner sameTail =
  rewrite sym (passageOldSplit passage) in
  rewrite sym (passageNewSplit passage) in
  prefixOwnedPreservesExternal nameEq actor trail owned
    (MoreTransitions (passageOldCross passage) (MoreTransitions (passageOldRoot passage) (passageOldTail passage)))
    (MoreTransitions (passageNewRoot passage) (MoreTransitions (passageNewCross passage) (passageNewTail passage)))
    (SkipLeftInternal (passageOldCross passage) (MoreTransitions (passageOldRoot passage) (passageOldTail passage))
      (\root => absurd (trans (sym (rootInputHasNoPhaseOwner nameEq (passageOldCross passage) root)) oldOwner))
      (MatchExternalInput (OInsert (passageRoot passage) Root (passageComponent passage))
        (passageOldRoot passage) (passageOldTail passage) (RootInsertStep (passageOldRootAction passage))
        (passageNewRoot passage) (MoreTransitions (passageNewCross passage) (passageNewTail passage))
        (RootInsertStep (passageNewRootAction passage))
        (passageOldRootAction passage) (passageNewRootAction passage)
        (SkipRightInternal (passageNewCross passage) (passageNewTail passage)
          (\root => absurd (trans (sym (rootInputHasNoPhaseOwner nameEq (passageNewCross passage) root)) newOwner)) sameTail)))
