module DGamma.CP5ReachedAmbient

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP5TrivialAmbient
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor just the real checked transition as in Eq. (52). The historical
||| label supplies its effect at its own source only, not at a later cut.
export
0 reachedEdgeAmbient :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  {trace : Transitions first last} ->
  (edge : Transition before afterState) -> OccursIn edge trace ->
  TraceNoAmbientWrites trace -> worldState afterState = worldState before
reachedEdgeAmbient {before} {afterState} (Fired nameEq keyEq action tag checked) occurs silent =
  case actualTransitionEffectFrame nameEq keyEq action tag before afterState checked of
    MkActualEffectFrame related =>
      observe (partialEffectMapFor nameEq keyEq action tag before (projectEffectState @{nameEq} before)) Refl related
  where
    0 observe : (output : Maybe (EffectState name key value world)) ->
      partialEffectMapFor nameEq keyEq action tag before (projectEffectState @{nameEq} before) = output ->
      PartialRelated (EffectState name key value world) (EffectStateRelated keyEq)
        output (Just (projectEffectState @{nameEq} afterState)) ->
      worldState afterState = worldState before
    observe (Just output) runs (PartialDefined seen) = trans (sym (ambientExact seen))
      (silent (actionOwner action)
        (ActualForwardGenerator before afterState nameEq keyEq action tag checked occurs Refl)
        (projectEffectState @{nameEq} before) output runs)

||| Every actual finite segment embedded in the tape leaves ambient alone.
||| The embedding authenticates source and target of each checked edge.
export
0 reachedSegmentAmbient :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, start, end : SystemState name key value world error} ->
  {trace : Transitions first last} ->
  (segment : Transitions start end) ->
  ({before, afterState : SystemState name key value world error} ->
    (edge : Transition before afterState) -> OccursIn edge segment -> OccursIn edge trace) ->
  TraceNoAmbientWrites trace -> worldState end = worldState start
reachedSegmentAmbient NoTransitions _ _ = Refl
reachedSegmentAmbient (MoreTransitions edge rest) embed silent =
  trans (reachedSegmentAmbient rest (\later, there => embed later (OccursLater there)) silent)
    (reachedEdgeAmbient edge (embed edge OccursHere) silent)

||| Restrict the silence premise to the actual edge inventory of a segment.
export
0 noAmbientWritesUnderEmbedding :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, start, end : SystemState name key value world error} ->
  {trace : Transitions first last} -> {segment : Transitions start end} ->
  ({before, afterState : SystemState name key value world error} ->
    (edge : Transition before afterState) -> OccursIn edge segment -> OccursIn edge trace) ->
  TraceNoAmbientWrites trace -> TraceNoAmbientWrites segment
noAmbientWritesUnderEmbedding embed silent actor
    generator@(ActualForwardGenerator before afterState nameEq keyEq action tag checked there same) =
  silent actor (embedTraceGeneratorOccurrence embed generator)
noAmbientWritesUnderEmbedding embed silent actor
    generator@(IteratorForwardGenerator (StageFromAdvance ne ke actor t check there fiber found rem acc view life step rest suffix)) =
  silent actor (embedTraceGeneratorOccurrence embed generator)
noAmbientWritesUnderEmbedding embed silent actor
    generator@(IteratorYieldedGenerator (StageFromAdvance ne ke actor t check there fiber found rem acc view life step rest suffix) origin) =
  silent actor (embedTraceGeneratorOccurrence embed generator)

export
0 appendRightOccurrenceEmbedding :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last, before, afterState : SystemState name key value world error} ->
  (prior : Transitions first middle) -> {suffix : Transitions middle last} ->
  (edge : Transition before afterState) -> OccursIn edge suffix ->
  OccursIn edge (appendTransitions prior suffix)
appendRightOccurrenceEmbedding NoTransitions edge there = there
appendRightOccurrenceEmbedding (MoreTransitions _ rest) edge there =
  OccursLater (appendRightOccurrenceEmbedding rest edge there)
