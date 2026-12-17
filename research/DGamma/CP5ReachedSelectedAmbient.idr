module DGamma.CP5ReachedSelectedAmbient

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Core

import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceCapital
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R36NativeActionOccurs
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedSelectedSupport
import DGamma.CP5ReachedSelectedView
import DGamma.CP5TrivialAmbient
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back just the generator maps on checked occurrences. No monoid
||| independence or replay of historical checked orchestration is used.
export
0 reachedSelectionOccurrenceCapital :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids -> OccurrenceCapitalAt left right
reachedSelectionOccurrenceCapital {name} {key} {world} {error} {value} {ne} {ke} {initial} {left} {right} {ids} frame =
  go (physicalWordR ids) (\_, seen => seen)
  where
    0 source : {before, afterState : SystemState name key value world error} ->
      (hop : Transition before afterState) -> OccursIn hop right -> ActionOccurs (transitionAction hop) left
    source hop happens = case candidateIDPeerBack ids (reachedLocatedEdge right hop happens) of
      (peer ** _ ** _) => l3r36NativeActionOccurs peer

    0 control : {before, afterState : SystemState name key value world error} ->
      (action : Action name key value world error) -> isLifecycleAction action = False -> (tag : RuleTag) ->
      (checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
      OccursIn (Fired {before} {afterState} ne ke action tag checked) right ->
      OccurrenceCapital left (Fired {before} {afterState} ne ke action tag checked)
    control action orchestration tag checked seen = capitalOfRecheckedControlOccurrence ne ke action orchestration
      (wordAligned (physicalWordL ids)) (source (Fired ne ke action tag checked) seen) tag checked

    0 reject : {before, afterState : SystemState name key value world error} ->
      (action : Action name key value world error) -> (tag : RuleTag) -> cursorSafeLabel action tag = False ->
      (checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
      OccursIn (Fired {before} {afterState} ne ke action tag checked) right ->
      OccurrenceCapital left (Fired {before} {afterState} ne ke action tag checked)
    reject action tag no checked seen = void (absurd (trans (sym no) (fst (cursorAtOccurrence
      (physicalWordR ids) (candidateSafe frame) (literalCursorsEmpty ne initial (selectionEmpty frame))
      (Fired ne ke action tag checked) seen))))

    0 run : {before, afterState : SystemState name key value world error} ->
      (action : Action name key value world error) -> (tag : RuleTag) ->
      (checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
      OccursIn (Fired {before} {afterState} ne ke action tag checked) right ->
      OccurrenceCapital left (Fired {before} {afterState} ne ke action tag checked)
    run action@(OInsert _ _ _) tag checked seen = control action Refl tag checked seen
    run action@(ORetire _) tag checked seen = control action Refl tag checked seen
    run action@(ORemove _) tag checked seen = control action Refl tag checked seen
    run action@(LBegin actor) tag checked seen = capitalOfRecheckedBeginOccurrence ne ke actor
      (wordAligned (physicalWordL ids)) (source (Fired ne ke action tag checked) seen) tag checked
    run (LAdvance actor) tag checked seen = reachedSelectionAdvanceCapital frame actor tag checked seen
    run action@(LDivert _) tag checked seen = reject action tag Refl checked seen
    run action@(LLeave _) tag checked seen = reject action tag Refl checked seen
    run action@(LUnload _) tag checked seen = reject action tag Refl checked seen

    0 go : {first : SystemState name key value world error} -> {part : Transitions first endR} ->
      {actions : List (Action name key value world error)} -> CanonicalWord ne ke actions part ->
      ({before, afterState : SystemState name key value world error} -> (hop : Transition before afterState) ->
        OccursIn hop part -> OccursIn hop right) -> OccurrenceCapitalAt left part
    go WordEnd _ step absent = void (noOccurrenceInEmpty absent)
    go (WordStep action tag checked _ tail) embed _ OccursHere = run action tag checked (embed (Fired ne ke action tag checked) OccursHere)
    go (WordStep _ _ _ _ tail) embed step (OccursLater later) =
      go tail (\hop, seen => embed hop (OccursLater seen)) step later

||| Only the ambient coordinate of the generator readback is used. It
||| transports no commutation or replay-independence law to the candidate.
export
0 reachedSelectionSilence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  TraceNoAmbientWrites left -> TraceNoAmbientWrites right
reachedSelectionSilence {name} {key} {world} {error} {value} {ke} {left} {right} frame silent actor generator origin output ran =
  compare (traceGeneratorMap old origin) Refl
    (replace {p = \rhs => PartialRelated (EffectState name key value world) (EffectStateRelated ke)
      (traceGeneratorMap old origin) rhs} ran (replayGeneratorMapsRelated read ke actor generator (effectStateReflexive ke origin)))
  where
    0 read : RelationalReplayCorrespondence name key world error value left right
    read = occurrenceCapitalReplay (reachedSelectionOccurrenceCapital frame)

    0 old : TraceEffectGenerator name key world error value actor left
    old = replayGeneratorOrigin read actor generator

    0 compare : (seen : Maybe (EffectState name key value world)) -> traceGeneratorMap old origin = seen ->
      PartialRelated (EffectState name key value world) (EffectStateRelated ke) seen (Just output) ->
      effectAmbient output = effectAmbient origin
    compare (Just oldOutput) exact (PartialDefined observed) = trans (sym (ambientExact observed))
      (silent actor old origin oldOutput exact)
