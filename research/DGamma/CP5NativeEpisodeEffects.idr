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
import Data.List.Elem
import Data.List.Quantifiers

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

public export
nativeForwardOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  NativeForward name key world error value nameEq keyEq trace -> name
nativeForwardOwner entry = actionOwner (forwardAction entry)

0 nativeForwardGenerator :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (entry : NativeForward name key world error value nameEq keyEq trace) ->
  (owner : name) -> nativeForwardOwner entry = owner ->
  TraceEffectTransformation name key world error value owner trace
nativeForwardGenerator {nameEq} {keyEq} (CaptureNativeForward before afterState action tag fires occurs)
  owner same = TraceGenerator
    (ActualForwardGenerator before afterState nameEq keyEq action tag fires occurs same)

0 resumeRelatedNative : {state : Type} -> {related : state -> state -> Type} ->
  {0 left, right : Maybe state} -> (step : PartialMap state) ->
  ((x, y : state) -> related x y -> PartialRelated state related (step x) (step y)) ->
  PartialRelated state related left right ->
  PartialRelated state related (resumeEpisode step left) (resumeEpisode step right)
resumeRelatedNative step respects PartialUndefined = PartialUndefined
resumeRelatedNative step respects (PartialDefined previous) = respects _ _ previous

0 forwardsRespect :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (word : List (NativeForward name key world error value nameEq keyEq trace)) ->
  {0 left, right : Maybe (EffectState name key value world)} ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq) left right ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    (runCanonicalEpisodes nativeForwardMap word left) (runCanonicalEpisodes nativeForwardMap word right)
forwardsRespect [] inputs = inputs
forwardsRespect {nameEq} {keyEq} (CaptureNativeForward before _ action tag _ _ :: rest) inputs =
  forwardsRespect rest (resumeRelatedNative (partialEffectMapFor nameEq keyEq action tag before)
    (partialEffectMapForRespects nameEq keyEq action tag before) inputs)

||| Stable partition: keep each actor's exact chronological map order.
public export
partitionNativeForwards :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (actor : name) ->
  List (NativeForward name key world error value nameEq keyEq trace) ->
  (List (NativeForward name key world error value nameEq keyEq trace),
   List (NativeForward name key world error value nameEq keyEq trace))
partitionNativeForwards nameEq actor [] = ([], [])
partitionNativeForwards nameEq actor (entry :: rest) =
  case decEq @{nameEq} (nativeForwardOwner entry) actor of
    Yes _ => (entry :: fst (partitionNativeForwards nameEq actor rest),
      snd (partitionNativeForwards nameEq actor rest))
    No _ => (fst (partitionNativeForwards nameEq actor rest),
      entry :: snd (partitionNativeForwards nameEq actor rest))

0 chosenNativeTransformation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (actor : name) -> List (NativeForward name key world error value nameEq keyEq trace) ->
  TraceEffectTransformation name key world error value actor trace
chosenNativeTransformation nameEq actor [] = TraceIdentity
chosenNativeTransformation nameEq actor (entry :: rest) =
  case decEq @{nameEq} (nativeForwardOwner entry) actor of
    Yes same => TraceCompose (chosenNativeTransformation nameEq actor rest)
      (nativeForwardGenerator entry actor same)
    No _ => chosenNativeTransformation nameEq actor rest

0 generatedNativeCompose :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (entry : NativeForward name key world error value nameEq keyEq trace) ->
  (actor : name) -> (same : nativeForwardOwner entry = actor) -> {0 tailOwner : name} ->
  (tail : TraceEffectTransformation name key world error value tailOwner trace) ->
  (input : Maybe (EffectState name key value world)) ->
  resumeEpisode (runTraceEffectTransformation tail) (resumeEpisode (nativeForwardMap entry) input) =
  resumeEpisode (partialCompose (runTraceEffectTransformation tail)
    (runTraceEffectTransformation (nativeForwardGenerator entry actor same))) input
generatedNativeCompose entry actor same tail Nothing = Refl
generatedNativeCompose {nameEq} {keyEq} (CaptureNativeForward before afterState action tag fires occurs)
  actor same tail (Just x) with (partialEffectMapFor nameEq keyEq action tag before x)
  generatedNativeCompose (CaptureNativeForward before afterState action tag fires occurs)
    actor same tail (Just x) | Nothing = Refl
  generatedNativeCompose (CaptureNativeForward before afterState action tag fires occurs)
    actor same tail (Just x) | Just y = Refl

0 chosenNativeRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (actor : name) -> (word : List (NativeForward name key world error value nameEq keyEq trace)) ->
  (input : Maybe (EffectState name key value world)) ->
  runCanonicalEpisodes nativeForwardMap (fst (partitionNativeForwards nameEq actor word)) input =
  resumeEpisode (runTraceEffectTransformation (chosenNativeTransformation nameEq actor word)) input
chosenNativeRun nameEq actor [] Nothing = Refl
chosenNativeRun nameEq actor [] (Just x) = Refl
chosenNativeRun {keyEq} nameEq actor
  (CaptureNativeForward before afterState action tag fires occurs :: rest) input
  with (decEq @{nameEq} (actionOwner action) actor)
  chosenNativeRun {keyEq} nameEq actor
    (CaptureNativeForward before afterState action tag fires occurs :: rest) input | Yes same =
      trans (chosenNativeRun nameEq actor rest
          (resumeEpisode (partialEffectMapFor nameEq keyEq action tag before) input))
        (generatedNativeCompose (CaptureNativeForward before afterState action tag fires occurs)
          actor same (chosenNativeTransformation nameEq actor rest) input)
  chosenNativeRun {keyEq} nameEq actor
    (CaptureNativeForward before afterState action tag fires occurs :: rest) input | No different =
      chosenNativeRun nameEq actor rest input

0 nativeAfterGeneratedCompose :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (entry : NativeForward name key world error value nameEq keyEq trace) ->
  (tailOwner : name) ->
  (tail : TraceEffectTransformation name key world error value tailOwner trace) ->
  (input : Maybe (EffectState name key value world)) ->
  resumeEpisode (nativeForwardMap entry) (resumeEpisode (runTraceEffectTransformation tail) input) =
  resumeEpisode (partialCompose (runTraceEffectTransformation (nativeForwardGenerator entry (nativeForwardOwner entry) Refl))
    (runTraceEffectTransformation tail)) input
nativeAfterGeneratedCompose entry tailOwner tail Nothing = Refl
nativeAfterGeneratedCompose (CaptureNativeForward before afterState action tag fires occurs)
  tailOwner tail (Just x) with (runTraceEffectTransformation tail x)
  nativeAfterGeneratedCompose (CaptureNativeForward before afterState action tag fires occurs)
    tailOwner tail (Just x) | Nothing = Refl
  nativeAfterGeneratedCompose (CaptureNativeForward before afterState action tag fires occurs)
    tailOwner tail (Just x) | Just y = Refl

0 commuteOptional : {state : Type} -> {eq : Equivalence state} ->
  (left, right : PartialMap state) -> PartialCommute eq left right ->
  (input : Maybe state) -> PartialRelated state (relation eq)
    (resumeEpisode (partialCompose left right) input)
    (resumeEpisode (partialCompose right left) input)
commuteOptional left right commute Nothing = PartialUndefined
commuteOptional left right commute (Just x) = commute x

0 chosenAcrossForeign :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  (actor : name) -> (entry : NativeForward name key world error value nameEq keyEq trace) ->
  Not (nativeForwardOwner entry = actor) ->
  (word : List (NativeForward name key world error value nameEq keyEq trace)) ->
  (input : Maybe (EffectState name key value world)) ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    (runCanonicalEpisodes nativeForwardMap (fst (partitionNativeForwards nameEq actor word))
      (resumeEpisode (nativeForwardMap entry) input))
    (resumeEpisode (nativeForwardMap entry)
      (runCanonicalEpisodes nativeForwardMap (fst (partitionNativeForwards nameEq actor word)) input))
chosenAcrossForeign {keyEq} nameEq independent actor entry distinct word input =
  rewrite chosenNativeRun nameEq actor word (resumeEpisode (nativeForwardMap entry) input) in
  rewrite chosenNativeRun nameEq actor word input in
  rewrite generatedNativeCompose entry (nativeForwardOwner entry) Refl
    (chosenNativeTransformation nameEq actor word) input in
  rewrite nativeAfterGeneratedCompose entry actor (chosenNativeTransformation nameEq actor word) input in
  commuteOptional {eq = EffectStateEquivalence keyEq}
    (runTraceEffectTransformation (chosenNativeTransformation nameEq actor word))
    (runTraceEffectTransformation (nativeForwardGenerator entry (nativeForwardOwner entry) Refl))
    (generatedMonoidsCommute independent actor (nativeForwardOwner entry) (\same => distinct (sym same))
      (chosenNativeTransformation nameEq actor word)
      (nativeForwardGenerator entry (nativeForwardOwner entry) Refl)) input

||| Stable effect-only hoist of one entire actor projection. In particular,
||| an earlier key declaration can be crossed here without claiming the
||| corresponding native rule is enabled on the crossed registry cut.
export
0 partitionNativeForwardsPreserves :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  (actor : name) -> (word : List (NativeForward name key world error value nameEq keyEq trace)) ->
  (input : Maybe (EffectState name key value world)) ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    (runCanonicalEpisodes nativeForwardMap word input)
    (runCanonicalEpisodes nativeForwardMap (snd (partitionNativeForwards nameEq actor word))
      (runCanonicalEpisodes nativeForwardMap (fst (partitionNativeForwards nameEq actor word)) input))
partitionNativeForwardsPreserves nameEq independent actor [] Nothing = PartialUndefined
partitionNativeForwardsPreserves {keyEq} nameEq independent actor [] (Just x) =
  PartialDefined (effectStateReflexive keyEq x)
partitionNativeForwardsPreserves {keyEq} nameEq independent actor (entry :: rest) input
  with (decEq @{nameEq} (nativeForwardOwner entry) actor)
  partitionNativeForwardsPreserves nameEq independent actor (entry :: rest) input | Yes same =
    partitionNativeForwardsPreserves nameEq independent actor rest (resumeEpisode (nativeForwardMap entry) input)
  partitionNativeForwardsPreserves {keyEq} nameEq independent actor (entry :: rest) input | No different =
    composeEpisodeObservations (transitive (EffectStateEquivalence keyEq))
      (partitionNativeForwardsPreserves nameEq independent actor rest (resumeEpisode (nativeForwardMap entry) input))
      (forwardsRespect (snd (partitionNativeForwards nameEq actor rest))
        (chosenAcrossForeign nameEq independent actor entry different rest input))

0 chosenAfterRemovingForeign :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (wanted, removed : name) -> Not (wanted = removed) ->
  (word : List (NativeForward name key world error value nameEq keyEq trace)) ->
  fst (partitionNativeForwards nameEq wanted (snd (partitionNativeForwards nameEq removed word))) =
  fst (partitionNativeForwards nameEq wanted word)
chosenAfterRemovingForeign nameEq wanted removed distinct [] = Refl
chosenAfterRemovingForeign nameEq wanted removed distinct (entry :: rest)
  with (decEq @{nameEq} (nativeForwardOwner entry) removed)
  chosenAfterRemovingForeign nameEq wanted removed distinct (entry :: rest) | Yes removedSame
    with (decEq @{nameEq} (nativeForwardOwner entry) wanted)
    chosenAfterRemovingForeign nameEq wanted removed distinct (entry :: rest) | Yes removedSame | Yes wantedSame =
      void (distinct (trans (sym wantedSame) removedSame))
    chosenAfterRemovingForeign nameEq wanted removed distinct (entry :: rest) | Yes removedSame | No wantedDifferent =
      chosenAfterRemovingForeign nameEq wanted removed distinct rest
  chosenAfterRemovingForeign nameEq wanted removed distinct (entry :: rest) | No removedDifferent
    with (decEq @{nameEq} (nativeForwardOwner entry) wanted)
    chosenAfterRemovingForeign nameEq wanted removed distinct (entry :: rest) | No removedDifferent | Yes wantedSame =
      cong (entry ::) (chosenAfterRemovingForeign nameEq wanted removed distinct rest)
    chosenAfterRemovingForeign nameEq wanted removed distinct (entry :: rest) | No removedDifferent | No wantedDifferent =
      chosenAfterRemovingForeign nameEq wanted removed distinct rest

||| Captured per-actor effect episode, including that actor's exact native
||| table resets. This is a denotation on projected effects, not on registries.
public export
nativeEffectEpisode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  List (NativeForward name key world error value nameEq keyEq trace) ->
  name -> PartialEffectMap name key value world
nativeEffectEpisode nameEq word actor start =
  runCanonicalEpisodes nativeForwardMap (fst (partitionNativeForwards nameEq actor word)) (Just start)

0 noInputNoRun : {letter, state : Type} ->
  (step : letter -> PartialMap state) -> (word : List letter) ->
  runCanonicalEpisodes step word Nothing = Nothing
noInputNoRun step [] = Refl
noInputNoRun step (_ :: rest) = noInputNoRun step rest

0 resumeNativeEffectEpisode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (word : List (NativeForward name key world error value nameEq keyEq trace)) ->
  (actor : name) -> (input : Maybe (EffectState name key value world)) ->
  resumeEpisode (nativeEffectEpisode nameEq word actor) input =
  runCanonicalEpisodes nativeForwardMap (fst (partitionNativeForwards nameEq actor word)) input
resumeNativeEffectEpisode nameEq word actor Nothing =
  sym (noInputNoRun nativeForwardMap (fst (partitionNativeForwards nameEq actor word)))
resumeNativeEffectEpisode nameEq word actor (Just x) = Refl

0 otherActorsUnchanged :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (word : List (NativeForward name key world error value nameEq keyEq trace)) ->
  (actor : name) -> (order : List name) -> Not (Elem actor order) ->
  (input : Maybe (EffectState name key value world)) ->
  runCanonicalEpisodes (nativeEffectEpisode nameEq (snd (partitionNativeForwards nameEq actor word))) order input =
  runCanonicalEpisodes (nativeEffectEpisode nameEq word) order input
otherActorsUnchanged nameEq word actor [] absent input = Refl
otherActorsUnchanged nameEq word actor (other :: rest) absent input =
  rewrite resumeNativeEffectEpisode nameEq (snd (partitionNativeForwards nameEq actor word)) other input in
  rewrite resumeNativeEffectEpisode nameEq word other input in
  rewrite chosenAfterRemovingForeign nameEq other actor (\same => absent (rewrite same in Here)) word in
  otherActorsUnchanged nameEq word actor rest (\present => absent (There present))
    (runCanonicalEpisodes nativeForwardMap (fst (partitionNativeForwards nameEq other word)) input)

0 withoutHead : {name : Type} -> {x, y : name} -> {rest : List name} ->
  Not (x = y) -> Elem x (y :: rest) -> Elem x rest
withoutHead different Here = void (different Refl)
withoutHead different (There later) = later

0 otherOwnersCovered :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (actor : name) -> {order : List name} ->
  (word : List (NativeForward name key world error value nameEq keyEq trace)) ->
  All (\entry => Elem (nativeForwardOwner entry) (actor :: order)) word ->
  All (\entry => Elem (nativeForwardOwner entry) order) (snd (partitionNativeForwards nameEq actor word))
otherOwnersCovered nameEq actor [] [] = []
otherOwnersCovered nameEq actor (entry :: rest) (current :: covered)
  with (decEq @{nameEq} (nativeForwardOwner entry) actor)
  otherOwnersCovered nameEq actor (entry :: rest) (current :: covered) | Yes same =
    otherOwnersCovered nameEq actor rest covered
  otherOwnersCovered nameEq actor (entry :: rest) (current :: covered) | No different =
    withoutHead different current :: otherOwnersCovered nameEq actor rest covered

||| Factor a whole actual-forward word into one denotation per raw name in
||| *any* duplicate-free covering order, including all orchestration owners.
||| No extra commutation law: the crossing is from native TraceIndependent.
export
0 nativeEffectEpisodesPreserve :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  (order : List name) -> UniqueKeys order ->
  (word : List (NativeForward name key world error value nameEq keyEq trace)) ->
  All (\entry => Elem (nativeForwardOwner entry) order) word ->
  (input : Maybe (EffectState name key value world)) ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    (runCanonicalEpisodes nativeForwardMap word input)
    (runCanonicalEpisodes (nativeEffectEpisode nameEq word) order input)
nativeEffectEpisodesPreserve nameEq independent [] UniqueNil [] [] Nothing = PartialUndefined
nativeEffectEpisodesPreserve {keyEq} nameEq independent [] UniqueNil [] [] (Just x) =
  PartialDefined (effectStateReflexive keyEq x)
nativeEffectEpisodesPreserve nameEq independent [] UniqueNil (_ :: _) (present :: _) input =
  void (absent present)
  where
    0 absent : {a : Type} -> {x : a} -> Elem x [] -> Void
    absent Here impossible
    absent (There _) impossible
nativeEffectEpisodesPreserve {keyEq} nameEq independent (actor :: order) (UniqueCons absent unique)
  word covered input =
  rewrite resumeNativeEffectEpisode nameEq word actor input in
  rewrite sym (otherActorsUnchanged nameEq word actor order absent
    (runCanonicalEpisodes nativeForwardMap (fst (partitionNativeForwards nameEq actor word)) input)) in
  composeEpisodeObservations (transitive (EffectStateEquivalence keyEq))
    (partitionNativeForwardsPreserves nameEq independent actor word input)
    (nativeEffectEpisodesPreserve nameEq independent order unique (snd (partitionNativeForwards nameEq actor word))
      (otherOwnersCovered nameEq actor word covered)
      (runCanonicalEpisodes nativeForwardMap (fst (partitionNativeForwards nameEq actor word)) input))

0 flipObservation : {state : Type} -> {eq : Equivalence state} -> {0 l, r : Maybe state} ->
  PartialRelated state (relation eq) l r -> PartialRelated state (relation eq) r l
flipObservation PartialUndefined = PartialUndefined
flipObservation {eq} (PartialDefined observed) = PartialDefined (symmetric eq observed)

||| Native runCanonicalEpisodes witness for the effect projection of the
||| input trace; the order need not be physically executable in that order.
export
0 runNativeEffectEpisodes :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {0 initial, finalState : SystemState name key value world error} ->
  {0 trace : Transitions initial finalState} ->
  (0 independent : TraceIndependent name key world error value keyEq trace) ->
  (aligned : AlignedTransitions name key world error value nameEq keyEq trace) ->
  (order : List name) -> UniqueKeys order ->
  All (\entry => Elem (nativeForwardOwner entry) order)
    (captureNativeForwards {whole = trace} (\occurrence => occurrence) aligned) ->
  PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
    (runCanonicalEpisodes
      (nativeEffectEpisode nameEq (captureNativeForwards {whole = trace} (\occurrence => occurrence) aligned))
      order (Just (projectEffectState @{nameEq} initial)))
    (Just (projectEffectState @{nameEq} finalState))
runNativeEffectEpisodes {keyEq} nameEq {trace} independent aligned order unique covered =
  composeEpisodeObservations (transitive (EffectStateEquivalence keyEq))
    (flipObservation {eq = EffectStateEquivalence keyEq}
      (nativeEffectEpisodesPreserve nameEq independent order unique
        (captureNativeForwards {whole = trace} (\occurrence => occurrence) aligned) covered
        (Just (projectEffectState @{nameEq} _))))
    (capturedNativeForwardsRun {whole = trace} (\occurrence => occurrence) aligned
      (PartialDefined (effectStateReflexive keyEq _)))
