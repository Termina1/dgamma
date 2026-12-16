module DGamma.CP5ConfluencePaperCounterexampleNative

import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality
import DGamma.CP5ConfluencePaperCounterexample
import DGamma.CP5ConfluencePaperCounterexampleLaws

%default total
%unbound_implicits off

public export
0 noCounterBindings : (table : CoeffectContext Void NoValues) -> bindings table = []
noCounterBindings (MkCoeffectContext [] _) = Refl
noCounterBindings (MkCoeffectContext (Bind never _ :: _) _) = void never

public export
CounterEffects : Type
CounterEffects = EffectState Nat Void NoValues Ambient

public export
counterProjection : CounterState -> CounterEffects
counterProjection = projectEffectState @{counterNameEq}

public export
0 ambientImpliesEffectAgreement : {0 left, right : CounterEffects} ->
  effectAmbient left = effectAmbient right -> EffectStateRelated counterKeyEq left right
ambientImpliesEffectAgreement {left} {right} ambient = MkEffectStateRelated ambient
  (\n => trans (noCounterBindings (effectTables left n)) (sym (noCounterBindings (effectTables right n))))

||| Definition 51 interpreted by the native step, after forgetting only the
||| registry controls that the native iterator evaluator does not take as
||| input. Its successful forward and its actual yielded inverse project
||| the paper ones at *every* system state, not just at the two finish cuts.
public export
data NativeYieldMatches : RootActor -> CounterState ->
  Maybe (IteratorStageOutcome Nat Void NoValues Ambient Void) -> Type where
  MatchesTerminal : {0 actor : RootActor} -> {0 origin : CounterState} ->
    {0 next : CounterEffects} -> {0 undo : PartialEffectMap Nat Void NoValues Ambient} ->
    (0 forwardAgrees : EffectStateRelated counterKeyEq next (counterProjection (iteratorForward actor origin))) ->
    (0 inverseAgrees : (input : CounterState) ->
      (restored : CounterEffects **
        (undo (counterProjection input) = Just restored,
         EffectStateRelated counterKeyEq restored (counterProjection (iteratorUndo actor origin input))))) ->
    (0 noContinuation : iteratorRest actor origin = Nothing) ->
    NativeYieldMatches actor origin (Just (IteratorYielded next undo
      (MkIteratorContinuation {deps = []} {provision = noKeys} [])))

public export
nativeSingleton : RootActor -> CounterEffects -> Maybe (IteratorStageOutcome Nat Void NoValues Ambient Void)
nativeSingleton actor = iteratorStageOutcomeComponentData counterNameEq counterKeyEq
  (rawActor actor) (swapComponent actor) EmptyView (swapStep actor) []

public export
0 singletonMatches : (actor : RootActor) -> (origin : CounterState) ->
  NativeYieldMatches actor origin (nativeSingleton actor (counterProjection origin))
singletonMatches actor (MkSystemState w fs) = MatchesTerminal
  (ambientImpliesEffectAgreement Refl)
  (\case MkSystemState v gs => (_ ** (Refl, ambientImpliesEffectAgreement Refl))) Refl

||| Definition 47 does not apply: this native effect has no registration
||| yield, and the paper state map leaves the entire registry unchanged.
public export
0 singletonDoesNotRegister : (actor : RootActor) -> (state : CounterState) ->
  (registrationYieldTag (swapStep actor) = Nothing,
   registry (iteratorForward actor state) = registry state)
singletonDoesNotRegister actor (MkSystemState _ _) = (Refl, Refl)

public export
CounterStage : {end : CounterState} -> Nat -> Transitions emptyRegistryStart end -> Type
CounterStage n trace = IteratorStage Nat Void Ambient Void NoValues n trace

public export
0 finishATransition : (w : Ambient) -> (b : CounterPhase) ->
  Transition (counterCut w Begun b) (counterCut (swapAmbient A w) Finished b)
finishATransition w b = Fired counterNameEq counterKeyEq (LAdvance 0) LFinishTag (counterFinishA w b)

public export
0 finishBTransition : (w : Ambient) -> (a : CounterPhase) ->
  Transition (counterCut w a Begun) (counterCut (swapAmbient B w) a Finished)
finishBTransition w a = Fired counterNameEq counterKeyEq (LAdvance 1) LFinishTag (counterFinishB w a)

public export
0 stageAtA : {0 end : CounterState} -> {0 trace : Transitions emptyRegistryStart end} ->
  (w : Ambient) -> (b : CounterPhase) -> OccursIn (finishATransition w b) trace -> CounterStage 0 trace
stageAtA w b occurs = StageFromAdvance counterNameEq counterKeyEq 0 LFinishTag (counterFinishA w b)
  occurs (counterFiber A Begun) Refl [swapStep A] id EmptyView Refl (swapStep A) [] SuffixHere

public export
0 stageAtB : {0 end : CounterState} -> {0 trace : Transitions emptyRegistryStart end} ->
  (w : Ambient) -> (a : CounterPhase) -> OccursIn (finishBTransition w a) trace -> CounterStage 1 trace
stageAtB w a occurs = StageFromAdvance counterNameEq counterKeyEq 1 LFinishTag (counterFinishB w a)
  occurs (counterFiber B Begun) Refl [swapStep B] id EmptyView Refl (swapStep B) [] SuffixHere

public export
0 occurrenceAMatches : {0 end : CounterState} -> {0 trace : Transitions emptyRegistryStart end} ->
  (w : Ambient) -> (b : CounterPhase) -> (occurs : OccursIn (finishATransition w b) trace) ->
  (origin : CounterState) ->
  NativeYieldMatches A origin (iteratorStageOutcome {trace = trace} (stageAtA w b occurs) (counterProjection origin))
occurrenceAMatches w b occurs = singletonMatches A

public export
0 occurrenceBMatches : {0 end : CounterState} -> {0 trace : Transitions emptyRegistryStart end} ->
  (w : Ambient) -> (a : CounterPhase) -> (occurs : OccursIn (finishBTransition w a) trace) ->
  (origin : CounterState) ->
  NativeYieldMatches B origin (iteratorStageOutcome {trace = trace} (stageAtB w a occurs) (counterProjection origin))
occurrenceBMatches w a occurs = singletonMatches B

0 aInAB : OccursIn (finishATransition Zero Fresh) traceAB
aInAB = OccursLater (OccursLater (OccursLater OccursHere))

0 bInAB : OccursIn (finishBTransition One Finished) traceAB
bInAB = OccursLater (OccursLater (OccursLater (OccursLater (OccursLater OccursHere))))

0 aInBA : OccursIn (finishATransition Zero Finished) traceBA
aInBA = OccursLater (OccursLater (OccursLater (OccursLater (OccursLater OccursHere))))

0 bInBA : OccursIn (finishBTransition Zero Fresh) traceBA
bInBA = OccursLater (OccursLater (OccursLater OccursHere))

public export
record NativeIteratorCorrespondence (end : CounterState)
  (trace : Transitions emptyRegistryStart end) where
  constructor MkNativeIteratorCorrespondence
  0 nativeA : CounterStage 0 trace
  0 nativeB : CounterStage 1 trace
  0 nativeAMatches : (origin : CounterState) ->
    NativeYieldMatches A origin (iteratorStageOutcome {trace = trace} nativeA (counterProjection origin))
  0 nativeBMatches : (origin : CounterState) ->
    NativeYieldMatches B origin (iteratorStageOutcome {trace = trace} nativeB (counterProjection origin))

public export
0 nativeAB : NativeIteratorCorrespondence (DPair.fst runAB) (fst (DPair.snd runAB))
nativeAB = MkNativeIteratorCorrespondence (stageAtA Zero Fresh aInAB) (stageAtB One Finished bInAB)
  (occurrenceAMatches Zero Fresh aInAB) (occurrenceBMatches One Finished bInAB)

public export
0 nativeBA : NativeIteratorCorrespondence (DPair.fst runBA) (fst (DPair.snd runBA))
nativeBA = MkNativeIteratorCorrespondence (stageAtA Zero Finished aInBA) (stageAtB Zero Fresh bInBA)
  (occurrenceAMatches Zero Finished aInBA) (occurrenceBMatches Zero Fresh bInBA)

||| Native TraceIndependent is intentionally stronger: (55)'s commutation
||| compares effect states *including* ambient. The actual forward generators
||| of AB fail that premise, so this is not a counterexample to native CP5.
public export
0 counterNotTraceIndependent :
  TraceIndependent Nat Void Ambient Void NoValues counterKeyEq traceAB -> Void
counterNotTraceIndependent independent =
  case generatedMonoidsCommute independent 0 1 (\case Refl impossible)
    (TraceGenerator (IteratorForwardGenerator (nativeA nativeAB)))
    (TraceGenerator (IteratorForwardGenerator (nativeB nativeAB)))
    (counterProjection emptyRegistryStart) of
    PartialDefined equivalent => case ambientExact equivalent of Refl impossible
