module DGamma.R239SourceTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R230SerialRootBegin
import DGamma.R230TypedFreshBegin
import DGamma.R230EmptyNeighborFinish
import DGamma.R230EmptyNeighborWindow
import DGamma.R222SerialReplayR214
import DGamma.R237SegmentedReplay
import DGamma.R239NeutralTail
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| An arbitrary earlier aligned prefix followed by a nonempty original
||| owner core, a genuine ordered singleton root, and a complete foreign
||| Begin/Finish. No target state or alternate trajectory is an input.
public export
record R239SourceTail
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (owner, actor, root : name) (component : Component key value world error) where
  constructor MkR239SourceTail
  sourceAmbient : world
  sourceRegistry : Registry name key value world error
  sourceFirst : SystemState name key value world error
  sourceCoreFirst : SystemState name key value world error
  sourceCoreNext : SystemState name key value world error
  sourceEarlier : Transitions sourceFirst sourceCoreFirst
  0 sourceEarlierAligned : AlignedTransitions name key world error value nameEq keyEq sourceEarlier
  sourceCoreHead : Transition sourceCoreFirst sourceCoreNext
  sourceCoreTail : Transitions sourceCoreNext (MkSystemState {name} {key} {value} {world} {error} sourceAmbient sourceRegistry)
  0 sourceCoreAligned : AlignedTransitions name key world error value nameEq keyEq (MoreTransitions sourceCoreHead sourceCoreTail)
  0 sourceRootAbsent : lookupFiber @{nameEq} root sourceRegistry = Nothing
  sourceRootChecked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component)
    (MkSystemState {name} {key} {value} {world} {error} sourceAmbient sourceRegistry) = Just (OInsertTag,
      MkSystemState {name} {key} {value} {world} {error} sourceAmbient (insertBinding @{nameEq} root (freshFiber component Root) sourceRegistry sourceRootAbsent))
  0 sourceForced : OrderedForcedRootBundle nameEq owner (MoreTransitions sourceCoreHead sourceCoreTail) []
    (MoreTransitions (Fired {before = (MkSystemState {name} {key} {value} {world} {error} sourceAmbient sourceRegistry)}
      {afterState = (MkSystemState {name} {key} {value} {world} {error} sourceAmbient
        (insertBinding @{nameEq} root (freshFiber component Root) sourceRegistry sourceRootAbsent))}
      nameEq keyEq (OInsert root Root component) OInsertTag sourceRootChecked) NoTransitions)
  sourceOpened : SystemState name key value world error
  sourceOpening : BeginStep nameEq keyEq actor
    (MkSystemState {name} {key} {value} {world} {error} sourceAmbient (insertBinding @{nameEq} root (freshFiber component Root) sourceRegistry sourceRootAbsent)) sourceOpened
  sourceFinished : SystemState name key value world error
  sourceFinish : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) sourceOpened = Just (LFinishTag, sourceFinished)
  0 foreignToOwner : Not (actor = owner)
  0 foreignToRoot : Not (actor = root)

||| The retained frame is the literal source earlier tape and owner core.
public export
r239Front : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  Transitions (sourceFirst input) (MkSystemState (sourceAmbient input) (sourceRegistry input))
r239Front input = appendTransitions (sourceEarlier input)
  (MoreTransitions (sourceCoreHead input) (sourceCoreTail input))

||| Execute only the native labels of the original complete neighbor and
||| root, in that new order. The alternative license never enters this code.
public export
r239ReplaySourceTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} -> (actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  Maybe (SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] [])
r239ReplaySourceTail nameEq keyEq actor root component input =
  r239ReplayTail nameEq keyEq (MkSystemState (sourceAmbient input) (sourceRegistry input)) (r239Front input)
    (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input))
    (beginTransition (sourceOpening input))
    (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))

||| Native original order, with the same literal frame the evaluator retains.
public export
r239Original : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} -> (actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  Transitions (sourceFirst input) (sourceFinished input)
r239Original nameEq keyEq actor root component input = appendTransitions (r239Front input)
  (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input))
    (MoreTransitions (beginTransition (sourceOpening input))
      (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input)) NoTransitions)))
