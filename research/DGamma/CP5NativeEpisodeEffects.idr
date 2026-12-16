module DGamma.CP5NativeEpisodeEffects

import DGamma.Core

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Coeffects
import DGamma.Unified
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5CanonicalEpisodeAlgebra
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| A captured forward map from one physical occurrence of the native trace.
||| Interpret it on effect states; this does not replay the rule's control guards.
public export
record NativeForward
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {0 initial, finalState : SystemState name key value world error}
  (0 trace : Transitions initial finalState) where
  constructor CaptureNativeForward
  forwardBefore : SystemState name key value world error
  0 forwardAfter : SystemState name key value world error
  forwardAction : Action name key value world error
  forwardTag : RuleTag
  0 forwardFires : checkedApplyAction @{nameEq} @{keyEq} forwardAction forwardBefore =
    Just (forwardTag, forwardAfter)
  0 forwardOccurs : OccursIn
    (Fired {before = forwardBefore} {afterState = forwardAfter}
      nameEq keyEq forwardAction forwardTag forwardFires) trace

||| Use a prefix embedding so all retained generators refer to the same
||| original trace, even when the fold is recursing on its suffix.
public export
captureNativeForwards :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {0 initial, finalState, start, end : SystemState name key value world error} ->
  {0 whole : Transitions initial finalState} -> {0 suffix : Transitions start end} ->
  (0 embed : {0 before, afterState : SystemState name key value world error} ->
    {0 edge : Transition before afterState} -> OccursIn edge suffix -> OccursIn edge whole) ->
  AlignedTransitions name key world error value nameEq keyEq suffix ->
  List (NativeForward name key world error value nameEq keyEq whole)
captureNativeForwards embed AlignedEnd = []
captureNativeForwards embed (AlignedStep {first} {middle} action tag fires rest aligned) =
  CaptureNativeForward first middle action tag fires (embed OccursHere) ::
  captureNativeForwards (\occurrence => embed (OccursLater occurrence)) aligned

public export
nativeForwardMap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  NativeForward name key world error value nameEq keyEq trace ->
  PartialEffectMap name key value world
nativeForwardMap {nameEq} {keyEq} (CaptureNativeForward before _ action tag _ _) =
  partialEffectMapFor nameEq keyEq action tag before

0 observedForwardStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (before, afterState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 fires : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  {0 input : Maybe (EffectState name key value world)} ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    input (Just (projectEffectState @{nameEq} before)) ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    (resumeEpisode (partialEffectMapFor nameEq keyEq action tag before) input)
    (Just (projectEffectState @{nameEq} afterState))
observedForwardStep nameEq keyEq before afterState action tag fires (PartialDefined previous) =
  case actualTransitionEffectFrame nameEq keyEq action tag before afterState fires of
    MkActualEffectFrame fired =>
      composeEpisodeObservations (transitive (EffectStateEquivalence keyEq))
        (partialEffectMapForRespects nameEq keyEq action tag before _ _ previous) fired

||| Denotation theorem for the chronological word, with arbitrary equivalent
||| incoming effects. No normal-form placement or counterfactual firing needed.
export
0 capturedNativeForwardsRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {0 initial, finalState, start, end : SystemState name key value world error} ->
  {0 whole : Transitions initial finalState} -> {0 suffix : Transitions start end} ->
  (0 embed : {0 before, afterState : SystemState name key value world error} ->
    {0 edge : Transition before afterState} -> OccursIn edge suffix -> OccursIn edge whole) ->
  (aligned : AlignedTransitions name key world error value nameEq keyEq suffix) ->
  {0 input : Maybe (EffectState name key value world)} ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    input (Just (projectEffectState @{nameEq} start)) ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    (runCanonicalEpisodes nativeForwardMap (captureNativeForwards embed aligned) input)
    (Just (projectEffectState @{nameEq} end))
capturedNativeForwardsRun embed AlignedEnd input = input
capturedNativeForwardsRun {nameEq} {keyEq} embed
  (AlignedStep {first} {middle} action tag fires rest aligned) input =
  capturedNativeForwardsRun (\occurrence => embed (OccursLater occurrence)) aligned
    (observedForwardStep nameEq keyEq first middle action tag fires input)
