module DGamma.CP5ReachedOwnRecovery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RecoveryAccumulator
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4RecoveryReplay
import DGamma.CP4RecoverySelectedReplayStep
import DGamma.CP4RecoveryTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5L3R54BeginOwnEntries
import DGamma.CP5L3R54ForeignOwnEntries
import DGamma.CP5ReachedAmbient
import DGamma.CP5TrivialAmbient
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The row read from one application of the actual accumulator at the
||| current cut. Only ambient and the selected actor's own row are inputs.
public export
recoveredOwnBindings : {name, key, world : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (actor : name) -> AccumulatorHandle key value world ->
  EffectState name key value world -> List (Binding key value)
recoveredOwnBindings keyEq actor (MkAccumulatorHandle provision _ undo) state =
  bindings (ownedValues (localTable (undo (MkLocalState (effectAmbient state)
    (restrictOwnedPreservingOrder @{keyEq} provision (effectTables state actor))))))

0 sameOwnInputs : {name, key, world : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (actor : name) -> (handle : AccumulatorHandle key value world) ->
  (source, target : EffectState name key value world) ->
  effectAmbient source = effectAmbient target ->
  bindings (effectTables source actor) = bindings (effectTables target actor) ->
  recoveredOwnBindings keyEq actor handle source = recoveredOwnBindings keyEq actor handle target
sameOwnInputs keyEq actor (MkAccumulatorHandle provision _ undo) source target ambient rows =
  cong (bindings . ownedValues . localTable . undo)
    (cong2 MkLocalState ambient (canonicalNormalizationFromEqualBindings @{keyEq} provision
      (effectTables source actor) (effectTables target actor) rows))

0 recoveredReadback : {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (handle : AccumulatorHandle key value world) -> (source, output : EffectState name key value world) ->
  accumulatorEffectMap nameEq keyEq actor handle source = Just output ->
  bindings (effectTables output actor) = recoveredOwnBindings keyEq actor handle source
recoveredReadback nameEq keyEq actor (MkAccumulatorHandle provision _ undo) source _ Refl =
  cong bindings (effectTableAfterSetSelf nameEq actor
    (ownedValues (localTable (undo (MkLocalState (effectAmbient source)
      (restrictOwnedPreservingOrder @{keyEq} provision (effectTables source actor))))))
    (setEffectAmbient (localWorld (undo (MkLocalState (effectAmbient source)
      (restrictOwnedPreservingOrder @{keyEq} provision (effectTables source actor))))) source))

0 recoveredAcrossForeign :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, before, afterState : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  OccursIn (Fired {before} {afterState} nameEq keyEq action tag checked) trace -> TraceNoAmbientWrites trace ->
  (distinct : Not (actor = actionOwner action)) ->
  (model : AccumulatorModel name key world error value nameEq keyEq actor trace before) ->
  recoveredOwnBindings keyEq actor (modelHandle model) (projectEffectState @{nameEq} before) =
  recoveredOwnBindings keyEq actor
    (modelHandle (foreignStepPreservesAccumulatorModel nameEq keyEq actor action tag before afterState trace checked distinct model))
    (projectEffectState @{nameEq} afterState)
recoveredAcrossForeign nameEq keyEq actor {before} {afterState} trace action tag checked there silent distinct
    model@(MkAccumulatorModel fiber found undo live word factor confined) =
  sameOwnInputs keyEq actor (modelHandle model) (projectEffectState @{nameEq} before)
    (projectEffectState @{nameEq} afterState)
    (sym (reachedEdgeAmbient (Fired {before} {afterState} nameEq keyEq action tag checked) there silent))
    (l3r54ForeignOwnEntries nameEq keyEq actor action tag checked distinct)

||| Follow the concrete accumulator through the installed segment, using
||| its primitive inverse at each actual own yield, and only the unchanged
||| local inputs at a foreign edge. No moved/counterfactual callback is run.
export
0 reachedOwnRecoveryAlong :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, start, end : SystemState name key value world error} ->
  (trace : Transitions first last) -> (segment : Transitions start end) ->
  OccurrenceEmbedding segment trace ->
  InstalledTrace name key world error value nameEq keyEq actor segment ->
  TraceNoAmbientWrites trace ->
  (before : AccumulatorModel name key world error value nameEq keyEq actor trace start) ->
  (after : AccumulatorModel name key world error value nameEq keyEq actor trace end **
    recoveredOwnBindings keyEq actor (modelHandle before) (projectEffectState @{nameEq} start) =
    recoveredOwnBindings keyEq actor (modelHandle after) (projectEffectState @{nameEq} end))
reachedOwnRecoveryAlong _ _ _ _ NoTransitions _ (InstalledEnd _) _ model = (model ** Refl)
reachedOwnRecoveryAlong nameEq keyEq actor {start} trace
    (MoreTransitions {middle} (Fired nameEq keyEq action tag checked) rest) embed
    (InstalledStep action tag checked rest _ live) silent model =
  case decEq @{nameEq} actor (actionOwner action) of
    No distinct => case reachedOwnRecoveryAlong nameEq keyEq actor trace rest tailEmbed live silent
      (foreignStepPreservesAccumulatorModel nameEq keyEq actor action tag start middle trace checked distinct model) of
        (after ** follows) => (after ** trans
          (recoveredAcrossForeign nameEq keyEq actor trace action tag checked (embed edge OccursHere) silent distinct model) follows)
    Yes same => case selectedInstalledAccumulatorStep nameEq keyEq actor action tag start middle checked (sym same)
        trace (embed edge OccursHere) (installedTraceStartEvidence rest live) model of
      MkSelectedAccumulatorStep following from to ranFrom ranTo agrees =>
        case reachedOwnRecoveryAlong nameEq keyEq actor trace rest tailEmbed live silent following of
          (after ** follows) => (after ** trans (sym (recoveredReadback nameEq keyEq actor (modelHandle model)
            (projectEffectState @{nameEq} start) from ranFrom)) (trans (tablesExact agrees actor)
              (trans (recoveredReadback nameEq keyEq actor (modelHandle following)
                (projectEffectState @{nameEq} middle) to ranTo) follows)))
  where
    edge : Transition start middle
    edge = Fired nameEq keyEq action tag checked

    0 tailEmbed : OccurrenceEmbedding rest trace
    tailEmbed hop there = embed hop (OccursLater there)

evaluatedAccumulator : {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  AccumulatorHandle key value world -> EffectState name key value world -> EffectState name key value world
evaluatedAccumulator nameEq keyEq actor (MkAccumulatorHandle provision _ undo) state =
  let restored = undo (MkLocalState (effectAmbient state)
        (restrictOwnedPreservingOrder @{keyEq} provision (effectTables state actor)))
  in setEffectTable @{nameEq} actor (ownedValues (localTable restored))
    (setEffectAmbient (localWorld restored) state)

0 evaluatedAccumulatorRuns : {name, key, world : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (handle : AccumulatorHandle key value world) -> (source : EffectState name key value world) ->
  accumulatorEffectMap nameEq keyEq actor handle source = Just (evaluatedAccumulator nameEq keyEq actor handle source)
evaluatedAccumulatorRuns nameEq keyEq actor (MkAccumulatorHandle provision _ undo) source = Refl

0 openingReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {pre, opened, end : SystemState name key value world error} ->
  (tape : Transitions opened end) -> (begin : BeginStep nameEq keyEq actor pre opened) ->
  recoveredOwnBindings keyEq actor (modelHandle (beginAccumulatorModel nameEq keyEq actor tape begin))
    (projectEffectState @{nameEq} opened) = bindings (effectTables (projectEffectState @{nameEq} pre) actor)
openingReadback nameEq keyEq actor {opened} tape begin =
  readOutput (evaluatedAccumulator nameEq keyEq actor (modelHandle (beginAccumulatorModel nameEq keyEq actor tape begin))
      (projectEffectState @{nameEq} opened))
    (evaluatedAccumulatorRuns nameEq keyEq actor (modelHandle (beginAccumulatorModel nameEq keyEq actor tape begin))
      (projectEffectState @{nameEq} opened))
  where
    0 readOutput : (output : EffectState name key value world) ->
      accumulatorEffectMap nameEq keyEq actor (modelHandle (beginAccumulatorModel nameEq keyEq actor tape begin))
        (projectEffectState @{nameEq} opened) = Just output ->
      recoveredOwnBindings keyEq actor (modelHandle (beginAccumulatorModel nameEq keyEq actor tape begin))
        (projectEffectState @{nameEq} opened) = bindings (effectTables (projectEffectState @{nameEq} pre) actor)
    readOutput output runs =
      trans (sym (recoveredReadback nameEq keyEq actor (modelHandle (beginAccumulatorModel nameEq keyEq actor tape begin))
        (projectEffectState @{nameEq} opened) output runs))
        (trans (sym (tablesExact (beginAccumulatorRecovery nameEq keyEq actor tape begin output runs) actor))
          (sym (l3r54BeginOwnEntries nameEq keyEq actor begin)))

0 closingReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, before, afterState : SystemState name key value world error} ->
  {trace : Transitions first last} ->
  (closing : UnloadStep nameEq keyEq actor before afterState) ->
  (model : AccumulatorModel name key world error value nameEq keyEq actor trace before) ->
  recoveredOwnBindings keyEq actor (modelHandle model) (projectEffectState @{nameEq} before) =
  bindings (effectTables (projectEffectState @{nameEq} afterState) actor)
closingReadback nameEq keyEq actor {before} {afterState} closing model =
  case closingStepAccumulatorResult nameEq keyEq actor before afterState closing of
    MkClosingAccumulatorResult handle found restored runs related =>
      case justInjective (trans (sym found) (modelHandleAt model)) of
        Refl => trans (sym (recoveredReadback nameEq keyEq actor handle
          (projectEffectState @{nameEq} before) restored runs)) (tablesExact related actor)

||| The selected row recovers exactly at the physical Unload. This is the
||| own-row fragment of Cor. 62, with ambient silence in place of arbitrary
||| commutation (no statement about replay of the foreign word off the tape).
export
0 reachedClosedOwnRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, pre, afterState : SystemState name key value world error} ->
  (trace : Transitions first last) ->
  (episode : ClosedEpisode name key world error value nameEq keyEq actor pre afterState) ->
  OccurrenceEmbedding (closedTransitions episode) trace -> TraceNoAmbientWrites trace ->
  bindings (effectTables (projectEffectState @{nameEq} pre) actor) =
  bindings (effectTables (projectEffectState @{nameEq} afterState) actor)
reachedClosedOwnRecovery nameEq keyEq actor trace
    (MkClosedEpisode opened before begin body live done) embed silent =
  case reachedOwnRecoveryAlong nameEq keyEq actor (appendTransitions body (MoreTransitions (unloadTransition done) NoTransitions)) body
    (appendLeftOccurrenceEmbedding body (MoreTransitions (unloadTransition done) NoTransitions))
    live (noAmbientWritesUnderEmbedding embed silent)
    (beginAccumulatorModel nameEq keyEq actor (appendTransitions body (MoreTransitions (unloadTransition done) NoTransitions)) begin) of
    (lastModel ** held) => trans (sym (openingReadback nameEq keyEq actor
      (appendTransitions body (MoreTransitions (unloadTransition done) NoTransitions)) begin))
      (trans held (closingReadback nameEq keyEq actor done lastModel))
