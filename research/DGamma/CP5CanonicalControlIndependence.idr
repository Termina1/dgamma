module DGamma.CP5CanonicalControlIndependence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Core
import DGamma.Unified
import DGamma.Metatheory
import DGamma.CP5CanonicalPaperCounterexample
import DGamma.CP4SupportQuiescence
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
ControlEffects : Type
ControlEffects = EffectState Nat Void (const Unit) Bool

private
0 noBindings : (entries : List (Binding Void (const Unit))) -> entries = []
noBindings [] = Refl
noBindings (Bind key _ :: _) = void key

private
0 bitRelated : (left, right : ControlEffects) -> effectAmbient left = effectAmbient right -> EffectStateRelated noKeys left right
bitRelated left right same = MkEffectStateRelated same
  (\n => trans (noBindings (bindings (effectTables left n))) (sym (noBindings (bindings (effectTables right n)))))

public export
applyBitMode : Bool -> Bool -> Bool
applyBitMode False = id
applyBitMode True = not

private
0 bitCommutes : (a, b, input : Bool) -> applyBitMode a (applyBitMode b input) = applyBitMode b (applyBitMode a input)
bitCommutes False False _ = Refl
bitCommutes False True _ = Refl
bitCommutes True False _ = Refl
bitCommutes True True _ = Refl

private
composeMode : Bool -> Bool -> Bool
composeMode False b = b
composeMode True b = not b

private
0 composedBit : (a, b, input : Bool) -> applyBitMode a (applyBitMode b input) = applyBitMode (composeMode a b) input
composedBit False False _ = Refl
composedBit False True _ = Refl
composedBit True False _ = Refl
composedBit True True False = Refl
composedBit True True True = Refl

private
0 TracksMode : PartialEffectMap Nat Void (const Unit) Bool -> Bool -> Type
TracksMode f mode = (origin : ControlEffects) ->
  (next : ControlEffects ** (f origin = Just next,
    effectAmbient next = applyBitMode mode (effectAmbient origin)))

private
0 composeTracking : (f, g : PartialEffectMap Nat Void (const Unit) Bool) -> (a, b : Bool) ->
  TracksMode f a -> TracksMode g b -> TracksMode (partialCompose f g) (composeMode a b)
composeTracking f g a b tracksF tracksG origin = case tracksG origin of
  (middle ** (ranG, bitG)) => case tracksF middle of
    (end ** (ranF, bitF)) => (end ** (rewrite ranG in ranF,
      trans bitF (trans (cong (applyBitMode a) bitG) (composedBit a b (effectAmbient origin)))))

private
0 trackedCommute : (f, g : PartialEffectMap Nat Void (const Unit) Bool) -> (a, b : Bool) ->
  TracksMode f a -> TracksMode g b -> PartialCommute (EffectStateEquivalence noKeys) f g
trackedCommute f g a b tracksF tracksG origin = case composeTracking f g a b tracksF tracksG origin of
  (forward ** (ranForward, bitForward)) => case composeTracking g f b a tracksG tracksF origin of
    (backward ** (ranBackward, bitBackward)) => rewrite ranForward in rewrite ranBackward in
      PartialDefined (bitRelated forward backward (trans bitForward
        (trans (sym (composedBit a b (effectAmbient origin)))
          (trans (bitCommutes a b (effectAmbient origin))
            (trans (composedBit b a (effectAmbient origin)) (sym bitBackward))))))

private
0 trackedInversesAgree : (f, g : PartialEffectMap Nat Void (const Unit) Bool) -> (mode : Bool) ->
  TracksMode f mode -> TracksMode g mode -> PartialMapsEquivalent (EffectStateEquivalence noKeys) f g
trackedInversesAgree f g mode left right origin = case left origin of
  (outL ** (runL, bitL)) => case right origin of
    (outR ** (runR, bitR)) => rewrite runL in rewrite runR in
      PartialDefined (bitRelated outL outR (trans bitL (sym bitR)))

private
cutMode : (crossed : Bool) -> {actor, ordinal : Nat} -> ControlAdvanceCut actor ordinal -> Bool
cutMode _ RootIterCut = False
cutMode _ RootFinishCut = False
cutMode crossed ChildFinishCut = crossed

private
0 readKnownForward : (ne : DecEq Nat) -> (ke : DecEq Void) -> (crossed : Bool) -> {actor, ordinal : Nat} ->
  (cut : ControlAdvanceCut actor ordinal) ->
  TracksMode (fiberAdvanceRuntimeEffectMap ne ke actor (advanceFiberAt crossed cut)) (cutMode crossed cut)
readKnownForward ne ke crossed RootIterCut origin = (_ ** (Refl, Refl))
readKnownForward ne ke crossed RootFinishCut origin = (_ ** (Refl, Refl))
readKnownForward ne ke crossed ChildFinishCut origin = childRead crossed origin
  where
    0 childRead : (side : Bool) -> TracksMode (fiberAdvanceRuntimeEffectMap ne ke 2 (advanceFiberAt side ChildFinishCut)) side
    childRead False state = (_ ** (Refl, Refl))
    childRead True state = (_ ** (Refl, Refl))

private
0 advanceTrack : (crossed : Bool) -> (ne : DecEq Nat) -> (ke : DecEq Void) ->
  (before, after : ControlState) -> (actor : Nat) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (LAdvance actor) before = Just (tag, after)) ->
  OccursIn (Fired {before} {afterState = after} ne ke (LAdvance actor) tag checked)
    (certifiedTrace (controlExecution crossed)) ->
  (mode : Bool ** TracksMode (advanceRuntimeEffectMap ne ke actor before) mode)
advanceTrack crossed ne ke before after actor tag checked occurs =
  case inspectControlAdvance crossed ne ke actor tag checked occurs of
    (ordinal ** cut ** read) => (cutMode crossed cut ** \state =>
      rewrite read in readKnownForward ne ke crossed cut state)

private
0 noUnloadOccurred : {first, end, before, after : ControlState} ->
  {trace : Transitions first end} -> {actor : Nat} ->
  (step : Transition before after) -> transitionAction step = LUnload actor ->
  NoParentUnload actor trace -> OccursIn step trace -> Void
noUnloadOccurred step label (NoParentUnloadStep _ _ reject _) OccursHere = reject label
noUnloadOccurred step label (NoParentUnloadStep _ _ _ rest) (OccursLater later) = noUnloadOccurred step label rest later

private
0 actualTrack : (crossed : Bool) -> {before, after : ControlState} -> (step : Transition before after) ->
  OccursIn step (certifiedTrace (controlExecution crossed)) ->
  (mode : Bool ** TracksMode (partialEffectMap step) mode)
actualTrack crossed (Fired ne ke (OInsert _ _ _) _ _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (ORetire _) _ _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (ORemove _) _ _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (LBegin _) _ _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (LDivert _) _ _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (LLeave _) _ _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed step@(Fired ne ke (LUnload actor) _ _) occurs =
  void (noUnloadOccurred step Refl (controlNoUnload crossed actor) occurs)
actualTrack crossed {before} {after} (Fired ne ke (LAdvance actor) LIterTag checked) occurs =
  advanceTrack crossed ne ke before after actor LIterTag checked occurs
actualTrack crossed {before} {after} (Fired ne ke (LAdvance actor) LFinishTag checked) occurs =
  advanceTrack crossed ne ke before after actor LFinishTag checked occurs
actualTrack crossed {before} {after} (Fired ne ke (LAdvance actor) LDivertTag checked) occurs =
  advanceTrack crossed ne ke before after actor LDivertTag checked occurs
actualTrack crossed (Fired ne ke (LAdvance _) OInsertTag _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (LAdvance _) ORetireTag _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (LAdvance _) ORemoveTag _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (LAdvance _) LBeginTag _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (LAdvance _) LRaiseTag _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (LAdvance _) LLeaveTag _) occurs = (False ** \state => (_ ** (Refl, Refl)))
actualTrack crossed (Fired ne ke (LAdvance _) LUnloadTag _) occurs = (False ** \state => (_ ** (Refl, Refl)))

private
bitStep : (mode : Bool) -> Maybe Nat -> StepEffect Void (const Unit) Bool Void [] emptySpec
bitStep False tag = worldStep tag id idTwice
bitStep True tag = worldStep tag not toggleTwice

private
data BitCallback : {deps : List Void} -> {provision : CoeffectSpec Void} ->
  StepEffect Void (const Unit) Bool Void deps provision -> Type where
  BitStep : (mode : Bool) -> (tag : Maybe Nat) -> BitCallback (bitStep mode tag)

private
data BitProgram : {deps : List Void} -> {provision : CoeffectSpec Void} ->
  List (StepEffect Void (const Unit) Bool Void deps provision) -> Type where
  BitProgramEnd : {deps : List Void} -> {provision : CoeffectSpec Void} -> BitProgram {deps} {provision} []
  BitProgramStep : {deps : List Void} -> {provision : CoeffectSpec Void} ->
    {step : StepEffect Void (const Unit) Bool Void deps provision} ->
    {later : List (StepEffect Void (const Unit) Bool Void deps provision)} ->
    BitCallback step -> BitProgram later -> BitProgram (step :: later)

private
0 bitSuffixHead : {deps : List Void} -> {provision : CoeffectSpec Void} ->
  {all, rest : List (StepEffect Void (const Unit) Bool Void deps provision)} ->
  {head : StepEffect Void (const Unit) Bool Void deps provision} ->
  ReachableSuffix all (head :: rest) -> BitProgram all -> BitCallback head
bitSuffixHead SuffixHere (BitProgramStep cb _) = cb
bitSuffixHead (SuffixLater suffix) (BitProgramStep _ rest) = bitSuffixHead suffix rest

private
0 knownCutProgram : (crossed : Bool) -> {actor, ordinal : Nat} -> (cut : ControlAdvanceCut actor ordinal) ->
  (remaining : List (StepEffect Void (const Unit) Bool Void
    (dependencies (componentDependencies (fiberComponent (advanceFiberAt crossed cut))))
    (componentProvisions (fiberComponent (advanceFiberAt crossed cut))))) ->
  (accumulator : LocalState Void (const Unit) Bool (componentProvisions (fiberComponent (advanceFiberAt crossed cut))) ->
    LocalState Void (const Unit) Bool (componentProvisions (fiberComponent (advanceFiberAt crossed cut)))) ->
  (view : View Nat (dependencies (componentDependencies (fiberComponent (advanceFiberAt crossed cut))))) ->
  fiberLifecycle (advanceFiberAt crossed cut) = Reloading remaining accumulator view -> BitProgram remaining
knownCutProgram crossed RootIterCut _ _ _ Refl =
  BitProgramStep (BitStep False (Just 0)) (BitProgramStep (BitStep False (Just 1)) BitProgramEnd)
knownCutProgram crossed RootFinishCut _ _ _ Refl =
  BitProgramStep (BitStep False (Just 1)) BitProgramEnd
knownCutProgram crossed ChildFinishCut remaining accumulator view life = knownChild crossed remaining accumulator view life
  where
    0 knownChild : (side : Bool) ->
      (rem : List (StepEffect Void (const Unit) Bool Void
        (dependencies (componentDependencies (fiberComponent (advanceFiberAt side ChildFinishCut))))
        (componentProvisions (fiberComponent (advanceFiberAt side ChildFinishCut))))) ->
      (undo : LocalState Void (const Unit) Bool (componentProvisions (fiberComponent (advanceFiberAt side ChildFinishCut))) ->
        LocalState Void (const Unit) Bool (componentProvisions (fiberComponent (advanceFiberAt side ChildFinishCut)))) ->
      (vw : View Nat (dependencies (componentDependencies (fiberComponent (advanceFiberAt side ChildFinishCut))))) ->
      fiberLifecycle (advanceFiberAt side ChildFinishCut) = Reloading rem undo vw -> BitProgram rem
    knownChild False _ _ _ Refl = BitProgramStep (BitStep False Nothing) BitProgramEnd
    knownChild True _ _ _ Refl = BitProgramStep (BitStep True Nothing) BitProgramEnd

private
0 BitOutcome : (ControlEffects -> Maybe (IteratorStageOutcome Nat Void (const Unit) Bool Void)) -> Type
BitOutcome invoke = (mode : Bool ** continuation : IteratorContinuation Void (const Unit) Bool Void **
  ((origin : ControlEffects) ->
    (next : ControlEffects ** inverse : PartialEffectMap Nat Void (const Unit) Bool **
      (invoke origin = Just (IteratorYielded next inverse continuation),
       effectAmbient next = applyBitMode mode (effectAmbient origin), TracksMode inverse mode))))

private
0 evaluateKnownBitStage : (ne : DecEq Nat) -> (ke : DecEq Void) -> (actor : Nat) ->
  (fiber : Fiber Nat Void (const Unit) Bool Void) ->
  (view : View Nat (dependencies (componentDependencies (fiberComponent fiber)))) ->
  (step : StepEffect Void (const Unit) Bool Void
    (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber))) ->
  (rest : List (StepEffect Void (const Unit) Bool Void
    (dependencies (componentDependencies (fiberComponent fiber))) (componentProvisions (fiberComponent fiber)))) ->
  BitCallback step -> BitOutcome (iteratorStageOutcomeData ne ke actor fiber view step rest)
evaluateKnownBitStage ne ke actor (MkFiber (MkComponent (MkCoeffectSpec (k :: _) _) _ _) _ _ _ _) _ _ _ _ = void k
evaluateKnownBitStage ne ke actor (MkFiber (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec (k :: _) _) _) _ _ _ _) _ _ _ _ = void k
evaluateKnownBitStage ne ke actor fiber@(MkFiber (MkComponent (MkCoeffectSpec [] _) (MkCoeffectSpec [] _) _) _ _ _ _)
  EmptyView _ rest (BitStep mode tag) = (mode ** MkIteratorContinuation rest ** output mode)
  where
    0 output : (change : Bool) -> (origin : ControlEffects) ->
      (next : ControlEffects ** inverse : PartialEffectMap Nat Void (const Unit) Bool **
        (iteratorStageOutcomeData ne ke actor fiber EmptyView (bitStep change tag) rest origin =
          Just (IteratorYielded next inverse (MkIteratorContinuation rest)),
         effectAmbient next = applyBitMode change (effectAmbient origin), TracksMode inverse change))
    output False origin = (_ ** _ ** (Refl, Refl, \state => (_ ** (Refl, Refl))))
    output True origin = (_ ** _ ** (Refl, Refl, \state => (_ ** (Refl, Refl))))

private
0 iteratorTrack : (crossed : Bool) -> {actor : Nat} ->
  (stage : IteratorStage Nat Void Bool Void (const Unit) actor (certifiedTrace (controlExecution crossed))) ->
  BitOutcome (iteratorStageOutcome stage)
iteratorTrack crossed (StageFromAdvance ne ke actor tag checked occurs fiber found remaining accumulator view life step rest suffix) =
  case inspectControlAdvance crossed ne ke actor tag checked occurs of
    (ordinal ** cut ** read) => case justInjective (trans (sym found) read) of
      Refl => evaluateKnownBitStage ne ke actor (advanceFiberAt crossed cut) view step rest
        (bitSuffixHead suffix (knownCutProgram crossed cut remaining accumulator view life))

private
0 forwardFromYield : {first, end : ControlState} -> {tape : Transitions first end} -> {actor : Nat} ->
  (stage : IteratorStage Nat Void Bool Void (const Unit) actor tape) ->
  (origin, after : ControlEffects) -> (inverse : PartialEffectMap Nat Void (const Unit) Bool) ->
  (continuation : IteratorContinuation Void (const Unit) Bool Void) ->
  iteratorStageOutcome stage origin = Just (IteratorYielded after inverse continuation) ->
  traceGeneratorMap (IteratorForwardGenerator stage) origin = Just after
forwardFromYield (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ fired = rewrite fired in Refl

private
0 inverseFromYield : {first, end : ControlState} -> {tape : Transitions first end} -> {actor : Nat} ->
  (stage : IteratorStage Nat Void Bool Void (const Unit) actor tape) ->
  (origin, after, appliedAt : ControlEffects) -> (inverse : PartialEffectMap Nat Void (const Unit) Bool) ->
  (continuation : IteratorContinuation Void (const Unit) Bool Void) ->
  iteratorStageOutcome stage origin = Just (IteratorYielded after inverse continuation) ->
  traceGeneratorMap (IteratorYieldedGenerator stage origin) appliedAt = inverse appliedAt
inverseFromYield (StageFromAdvance _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ fired = rewrite fired in Refl

private
0 generatorTrack : (crossed : Bool) -> {actor : Nat} ->
  (gen : TraceEffectGenerator Nat Void Bool Void (const Unit) actor (certifiedTrace (controlExecution crossed))) ->
  (mode : Bool ** TracksMode (traceGeneratorMap gen) mode)
generatorTrack crossed (ActualForwardGenerator before after ne ke action tag checked occurs _) =
  actualTrack crossed (Fired {before} {afterState = after} ne ke action tag checked) occurs
generatorTrack crossed (IteratorForwardGenerator stage) = case iteratorTrack crossed stage of
  (mode ** continuation ** run) => (mode ** \state => case run state of
    (after ** inverse ** (ran, bit, _)) => (after ** (forwardFromYield stage state after inverse continuation ran, bit)))
generatorTrack crossed (IteratorYieldedGenerator stage foundAt) = case iteratorTrack crossed stage of
  (mode ** continuation ** run) => case run foundAt of
    (after ** inverse ** (ran, _, tracks)) => (mode ** \state => case tracks state of
      (end ** (undone, bit)) => (end ** (trans (inverseFromYield stage foundAt after state inverse continuation ran) undone, bit)))

private
0 transformationTrack : (crossed : Bool) -> {actor : Nat} ->
  (t : TraceEffectTransformation Nat Void Bool Void (const Unit) actor (certifiedTrace (controlExecution crossed))) ->
  (mode : Bool ** TracksMode (runTraceEffectTransformation t) mode)
transformationTrack crossed TraceIdentity = (False ** \state => (state ** (Refl, Refl)))
transformationTrack crossed (TraceGenerator gen) = generatorTrack crossed gen
transformationTrack crossed (TraceCompose left right) = case transformationTrack crossed left of
  (a ** tracksLeft) => case transformationTrack crossed right of
    (b ** tracksRight) => (composeMode a b ** composeTracking (runTraceEffectTransformation left)
      (runTraceEffectTransformation right) a b tracksLeft tracksRight)

private
0 controlStageStable : (crossed : Bool) -> {actor : Nat} ->
  (stage : IteratorStage Nat Void Bool Void (const Unit) actor (certifiedTrace (controlExecution crossed))) ->
  (foreign : PartialEffectMap Nat Void (const Unit) Bool) -> (origin, moved : ControlEffects) ->
  foreign origin = Just moved -> IteratorOutcomeStableUnder noKeys stage foreign origin
controlStageStable crossed stage foreign origin moved transformed = rewrite transformed in
  case iteratorTrack crossed stage of
    (mode ** continuation ** run) => case run moved of
      (leftAfter ** leftUndo ** (leftYield, _, leftTrack)) => case run origin of
        (rightAfter ** rightUndo ** (rightYield, _, rightTrack)) =>
          rewrite leftYield in rewrite rightYield in IteratorSuccessfulYieldsAgree Refl
            (trackedInversesAgree leftUndo rightUndo mode leftTrack rightTrack)

||| Full native Definition 60: on arbitrary effect origins, each actual or
||| reachable generator and each yielded inverse is a total identity/toggle
||| on the ambient bit, and a Void-key context has no entries. Composition
||| stays in this two-element monoid. The stage classifier retains the same
||| continuation and inverse mode independently of the foreign origin.
export
0 controlIndependent : (crossed : Bool) ->
  TraceIndependent Nat Void Bool Void (const Unit) noKeys (certifiedTrace (controlExecution crossed))
controlIndependent crossed = MkTraceIndependent
  (\_, _, _, left, right => case transformationTrack crossed left of
    (a ** tracksLeft) => case transformationTrack crossed right of
      (b ** tracksRight) => trackedCommute (runTraceEffectTransformation left) (runTraceEffectTransformation right) a b tracksLeft tracksRight)
  (\_, _, _, stage, other, origin => case transformationTrack crossed other of
    (_ ** tracks) => case tracks origin of
      (moved ** (ran, _)) => controlStageStable crossed stage (runTraceEffectTransformation other) origin moved ran)
