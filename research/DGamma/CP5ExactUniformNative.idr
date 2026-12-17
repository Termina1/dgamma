module DGamma.CP5ExactUniformNative

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactLegalCuts
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R65ActiveRow
import DGamma.Effects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One successfully dispatched native iterator in the original action
||| alphabet. NativeEvaluation records the actual capability, primitive
||| callback and inverse. There is no selection or final-state premise.
public export
record ExactLegalAdvance {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {initial, final : SystemState name key value world error} (original : Transitions initial final) (actor : name)
  (before, after : SystemState name key value world error) (component : Component key value world error)
  (head : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))
  (tail : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)))
  (undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) where
  constructor MkExactLegalAdvance
  0 cursorView : View name (dependencies (componentDependencies component))
  0 cursorPrior : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)
  0 cursorEdge : Transition before after
  0 cursorNative : L3R48NativeYield ne ke actor cursorEdge component cursorView head tail cursorPrior
  0 cursorInverse : stageInverse (nativeEvaluation cursorNative) = undo
  0 cursorReached : ExactLegalCut ne ke original before
  0 cursorAction : LocatedActionOccurrence (LAdvance actor) original

||| Read back just one successful native iterator, not a composed tape.
||| Recovery is the application of its yielded inverse to its own image.
||| The other inverse clause reads the stored local function on *probes*,
||| not the forward iterator at a detached or hypothetical native origin.
public export
record ExactAdvanceReading {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {initial, final : SystemState name key value world error} {original : Transitions initial final}
  {stage : name -> Type} {effect : (actor : name) -> stage actor -> EffFn gamma}
  (encode : SystemState name key value world error -> gamma)
  (observe : gamma -> EffectState name key value world)
  (decode : name -> (p : CoeffectSpec key) -> gamma -> LocalState key value world p)
  (represents : (actor : name) -> ExactCursorCode key value world error -> stage actor -> Type)
  (actor : name) {before, after : SystemState name key value world error} {component : Component key value world error}
  {head : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)}
  {tail : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))}
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)}
  (cursor : ExactLegalAdvance ne ke original actor before after component head tail undo) where
  constructor MkExactAdvanceReading
  paperStage : stage actor
  0 readCode : represents actor (MkExactCursorCode component (head :: tail)) paperStage
  0 readAdvance : fst (effect actor paperStage (encode before)) = encode after
  0 readRecovery : snd (effect actor paperStage (encode before)) (encode after) = encode before
  0 readCapturedInverse : (g : gamma) ->
    normalizeLocal @{ke} (componentProvisions component)
      (undo (normalizeLocal @{ke} (componentProvisions component) (decode actor (componentProvisions component) g))) =
    normalizeLocal @{ke} (componentProvisions component)
      (decode actor (componentProvisions component) (snd (effect actor paperStage (encode before)) g))
  0 readForeignRow : (owner : name) -> Not (actor = owner) -> (g : gamma) ->
    bindings (effectTables (observe (fst (effect actor paperStage g))) owner) = bindings (effectTables (observe g) owner)

||| Uniform native interpretation of the original actor maps. The same
||| coordinates, literal cursor interpretation, and full Def. 19 laws apply
||| before any normal form is chosen. Only a *checked* cursor is dispatched;
||| supplying this interpretation neither asserts that a proposed order is
||| executable nor supplies any two tapes' endpoint agreement.
public export
record ExactUniformNative {name, key, world, error, gamma : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {initial, final : SystemState name key value world error} (original : Transitions initial final)
  (stage : name -> Type) (effect : (actor : name) -> stage actor -> EffFn gamma) where
  constructor MkExactUniformNative
  encodeNative : SystemState name key value world error -> gamma
  observeNative : gamma -> EffectState name key value world
  decodeNative : name -> (p : CoeffectSpec key) -> gamma -> LocalState key value world p
  0 representsCursor : (actor : name) -> ExactCursorCode key value world error -> stage actor -> Type
  0 nativeLaws : ExactIteratorPairwise name gamma stage effect
  0 nativeFrame : {0 before, after : SystemState name key value world error} ->
    EffectStateRelated ke (projectEffectState @{ne} before) (projectEffectState @{ne} after) -> encodeNative before = encodeNative after
  0 nativeReached : {0 cut : SystemState name key value world error} -> ExactLegalCut ne ke original cut ->
    EffectStateRelated ke (projectEffectState @{ne} cut) (observeNative (encodeNative cut))
  0 nativeAdvance : (actor : name) -> {0 before, after : SystemState name key value world error} -> {0 component : Component key value world error} ->
    {0 head : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
    {0 tail : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
    {0 undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
    (cursor : ExactLegalAdvance ne ke original actor before after component head tail undo) ->
    ExactAdvanceReading {effect} encodeNative observeNative decodeNative representsCursor actor cursor
  0 cursorMeaning : (actor : name) -> (code : ExactCursorCode key value world error) -> (left, right : stage actor) ->
    representsCursor actor code left -> representsCursor actor code right ->
    ((g : gamma) -> fst (effect actor left g) = fst (effect actor right g),
     (origin, probe : gamma) -> snd (effect actor left origin) probe = snd (effect actor right origin) probe)
  0 nativeProbe : {0 cut : SystemState name key value world error} -> ExactLegalCut ne ke original cut ->
    (actor : name) -> (row : L3R65ActiveRow ne cut actor) ->
    (input : LocalState key value world (componentProvisions (activeComponent row))) ->
    (g : gamma ** normalizeLocal @{ke} (componentProvisions (activeComponent row)) (decodeNative actor (componentProvisions (activeComponent row)) g) =
      normalizeLocal @{ke} (componentProvisions (activeComponent row)) input)
