module DGamma.CP5ConfluencePaperCounterexampleNative

import DGamma.Core
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Unified
import Decidable.Equality
import Data.List.Elem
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

||| Definition 53's second observation. Lemma 56 reindexes tables but never
||| transforms ambient state. Absent entries and empty tables agree here.
public export
record PaperApproxBy (chi : NameBijection Nat) (left, right : CounterState) where
  constructor MkPaperApproxBy
  0 paperAmbientExact : worldState left = worldState right
  0 paperTablesExact : (n : Nat) ->
    bindings (effectTables (counterProjection left) (renameBackward chi n)) =
    bindings (effectTables (counterProjection right) n)

public export
0 counterApproxFromAmbient : {0 left, right : CounterState} ->
  (chi : NameBijection Nat) -> worldState left = worldState right -> PaperApproxBy chi left right
counterApproxFromAmbient {left} {right} chi ambient = MkPaperApproxBy ambient $ \n =>
  trans (noCounterBindings (effectTables (counterProjection left) (renameBackward chi n)))
        (sym (noCounterBindings (effectTables (counterProjection right) n)))

||| Definition 48 at either actor. The writes clause is stronger than
||| confinement (even the owner's table is untouched). With no keys, the
||| only remaining input to the reads clause is ambient state. This is
||| respect for ≈ by each individual map, not commutation of two maps at ≈.
public export
record CounterConfinement (actor : RootActor) where
  constructor MkCounterConfinement
  0 confinedForwardWrites : (state : CounterState) -> SameRegistry (iteratorForward actor state) state
  0 confinedInverseWrites : (origin, state : CounterState) -> SameRegistry (iteratorUndo actor origin state) state
  0 confinedForwardReads : (left, right : CounterState) -> worldState left = worldState right ->
    PaperApproxBy identityNameBijection (iteratorForward actor left) (iteratorForward actor right)
  0 confinedInverseReads : (origin, left, right : CounterState) -> worldState left = worldState right ->
    PaperApproxBy identityNameBijection (iteratorUndo actor origin left) (iteratorUndo actor origin right)

public export
0 counterConfined : (actor : RootActor) -> CounterConfinement actor
counterConfined actor = MkCounterConfinement forwardWrites (\_ => forwardWrites)
  forwardReads (\_ => forwardReads)
  where
    0 forwardWrites : (state : CounterState) -> SameRegistry (paperSwap actor state) state
    forwardWrites (MkSystemState _ _) = Refl
    0 forwardReads : (left, right : CounterState) -> worldState left = worldState right ->
      PaperApproxBy identityNameBijection (paperSwap actor left) (paperSwap actor right)
    forwardReads (MkSystemState l _) (MkSystemState r _) agree =
      counterApproxFromAmbient identityNameBijection (cong (swapAmbient actor) agree)

public export
0 counterNotApprox : (chi : NameBijection Nat) ->
  PaperApproxBy chi (DPair.fst runAB) (DPair.fst runBA) -> Void
counterNotApprox chi related = exactAmbientImpossible {left = DPair.fst runAB} {right = DPair.fst runBA}
  (snd (DPair.snd runAB)) (snd (DPair.snd runBA)) (paperAmbientExact related)

public export
0 beginBoth : Transitions emptyRegistryStart (counterCut Zero Begun Begun)
beginBoth = MoreTransitions counterInsertA $ MoreTransitions counterInsertB $
  MoreTransitions (Fired counterNameEq counterKeyEq (LBegin 0) LBeginTag (counterBeginA Zero Fresh)) $
  MoreTransitions (Fired counterNameEq counterKeyEq (LBegin 1) LBeginTag (counterBeginB Zero Begun)) NoTransitions

||| The two adjacent L-Finish rules after a common prefix. Both are applicable
||| at the cut, and each is still applicable when the other goes first.
public export
record AdjacentFinishes where
  constructor MkAdjacentFinishes
  0 reachableCut : Transitions emptyRegistryStart (counterCut Zero Begun Begun)
  0 cutWellFormed : registryWellFormed @{counterNameEq} @{counterKeyEq} (counterCut Zero Begun Begun) = True
  0 distinctFibers : Not (the Nat 0 = 1)
  0 independentFibers : PaperIndependent A B
  0 aFirst : checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance 0) (counterCut Zero Begun Begun) =
    Just (LFinishTag, counterCut One Finished Begun)
  0 thenB : checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance 1) (counterCut One Finished Begun) =
    Just (LFinishTag, DPair.fst runAB)
  0 bFirst : checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance 1) (counterCut Zero Begun Begun) =
    Just (LFinishTag, counterCut Zero Begun Finished)
  0 thenA : checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance 0) (counterCut Zero Begun Finished) =
    Just (LFinishTag, DPair.fst runBA)

public export
0 adjacentFinishes : AdjacentFinishes
adjacentFinishes = MkAdjacentFinishes beginBoth
  (checkedActionTargetValid counterNameEq counterKeyEq (LBegin 1) (counterCut Zero Begun Fresh) (counterCut Zero Begun Begun) LBeginTag (counterBeginB Zero Begun)) (\case Refl impossible) (paperIndependence A B)
  (counterFinishA Zero Begun) (counterFinishB One Finished)
  (counterFinishB Zero Begun) (counterFinishA Zero Finished)

||| Lemma 71(1)'s conclusion at this well-formed cut, with the original
||| endpoint retained. This asks for a real reverse path, not merely two
||| pointwise-composed effect maps at a state where the rules might not apply.
public export
SameAdjacentEndpoint : Type
SameAdjacentEndpoint =
  (mid : CounterState **
    (checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance 1) (counterCut Zero Begun Begun) = Just (LFinishTag, mid),
     checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance 0) mid = Just (LFinishTag, counterCut Two Finished Finished)))

public export
0 adjacentCannotKeepEndpoint : (premises : AdjacentFinishes) -> SameAdjacentEndpoint -> Void
adjacentCannotKeepEndpoint premises (mid ** (bFirst', aSecond')) =
  case justInjective (trans (sym (bFirst premises)) bFirst') of
    Refl => counterNotApprox identityNameBijection $ counterApproxFromAmbient identityNameBijection
      (cong (worldState . snd) (justInjective (trans (sym aSecond') (thenA premises))))

||| Exact equality (also ≈) is the missing half of the swap. Equation 53
||| alone does hold at both reached endpoints, even with no renaming at all.
public export
0 refuteLemma71SameState :
  (AdjacentFinishes,
   PaperSimeq (DPair.fst runAB) (DPair.fst runBA),
   Not SameAdjacentEndpoint,
   Not (PaperApproxBy identityNameBijection (DPair.fst runAB) (DPair.fst runBA)))
refuteLemma71SameState = (adjacentFinishes, registrySimeq counterSameRegistry,
  adjacentCannotKeepEndpoint adjacentFinishes, counterNotApprox identityNameBijection)
