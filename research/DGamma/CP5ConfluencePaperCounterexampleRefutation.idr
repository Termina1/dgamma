module DGamma.CP5ConfluencePaperCounterexampleRefutation

import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5ConfluencePaperCounterexample
import DGamma.CP5ConfluencePaperCounterexampleInputs
import DGamma.CP5ConfluencePaperCounterexampleLaws
import DGamma.CP5ConfluencePaperCounterexampleNative

%default total
%unbound_implicits off

public export
data EveryCut : (CounterState -> Type) -> {0 first, end : CounterState} ->
  Transitions first end -> Type where
  EndCut : {0 state : CounterState} -> {0 predicate : CounterState -> Type} ->
    predicate state -> EveryCut predicate (NoTransitions {state})
  MoreCuts : {0 first, middle, end : CounterState} -> {0 predicate : CounterState -> Type} ->
    {0 step : Transition first middle} -> {0 rest : Transitions middle end} ->
    predicate first -> EveryCut predicate rest -> EveryCut predicate (MoreTransitions step rest)

public export
CounterWellFormed : CounterState -> Type
CounterWellFormed state = registryWellFormed @{counterNameEq} @{counterKeyEq} state = True

0 allCutsWellFormed : {0 first, end : CounterState} ->
  (trace : Transitions first end) ->
  AlignedTransitions Nat Void Ambient Void NoValues counterNameEq counterKeyEq trace ->
  CounterWellFormed first -> EveryCut CounterWellFormed trace
allCutsWellFormed NoTransitions AlignedEnd initial = EndCut initial
allCutsWellFormed (MoreTransitions (Fired _ _ action tag equation) rest) (AlignedStep action tag equation rest aligned) initial =
  MoreCuts initial (allCutsWellFormed rest aligned (checkedTransitionTargetValid (Fired counterNameEq counterKeyEq action tag equation)))

0 alignedAB : AlignedTransitions Nat Void Ambient Void NoValues counterNameEq counterKeyEq traceAB
alignedAB = AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ $
  AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ AlignedEnd

0 alignedBA : AlignedTransitions Nat Void Ambient Void NoValues counterNameEq counterKeyEq traceBA
alignedBA = AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ $
  AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ $ AlignedStep _ _ _ _ AlignedEnd

0 counterFiberClean : (fiber : Fiber Nat Void NoValues Ambient Void) -> fiberNotFailed fiber = True
counterFiberClean (MkFiber _ _ _ _ (Inactive (Just never))) = void never
counterFiberClean (MkFiber _ _ _ _ (Inactive Nothing)) = Refl
counterFiberClean (MkFiber _ _ _ _ (Reloading _ _ _)) = Refl
counterFiberClean (MkFiber _ _ _ _ (Active _ _)) = Refl
counterFiberClean (MkFiber _ _ _ _ (Unloading _ _ _)) = Refl

0 counterEntriesClean : (entries : List (Binding Nat (FiberAt Nat Void NoValues Ambient Void))) ->
  allList (notFailedEntry {key = Void} {value = NoValues} {world = Ambient} {error = Void}) entries = True
counterEntriesClean [] = Refl
counterEntriesClean (Bind n fiber :: rest) =
  rewrite counterFiberClean fiber in counterEntriesClean rest

public export
CounterClean : CounterState -> Type
CounterClean state = noFailedFibers state = True

0 allCutsClean : {first, end : CounterState} -> (trace : Transitions first end) -> EveryCut CounterClean trace
allCutsClean {first} NoTransitions = EndCut (counterEntriesClean (bindings (registry first)))
allCutsClean {first} (MoreTransitions step rest) =
  MoreCuts (counterEntriesClean (bindings (registry first))) (allCutsClean rest)

0 counterPrecedenceAcyclic : (state : CounterState) -> PrecedenceAcyclic counterNameEq state
counterPrecedenceAcyclic state n (PrecedenceOne edge) = void (edgeKey edge)
counterPrecedenceAcyclic state n (PrecedenceMore edge rest) = void (edgeKey edge)

public export
counterSupport : Nat -> Bool
counterSupport Z = True
counterSupport (S Z) = True
counterSupport (S (S n)) = False

0 counterSolvesSupport : (w : Ambient) ->
  SupportSolution @{counterNameEq} @{counterKeyEq} counterSupport (counterCut w Finished Finished)
counterSolvesSupport w Z = Refl
counterSolvesSupport w (S Z) = Refl
counterSolvesSupport w (S (S n)) = Refl

0 rootAtEndpoint : (w : Ambient) -> (n : Nat) -> (fiber : Fiber Nat Void NoValues Ambient Void) ->
  lookupFiber @{counterNameEq} n (registry (counterCut w Finished Finished)) = Just fiber ->
  fiberParent fiber = Root
rootAtEndpoint w Z _ found = cong fiberParent (sym (justInjective found))
rootAtEndpoint w (S Z) _ found = cong fiberParent (sym (justInjective found))
rootAtEndpoint w (S (S n)) _ Refl impossible

0 noSupportEdge : (w : Ambient) -> (lower, upper : Nat) ->
  SupportEdge counterNameEq (counterCut w Finished Finished) lower upper -> Void
noSupportEdge w lower upper (SupportPrecedence edge) = void (edgeKey edge)
noSupportEdge w lower upper (SupportParent (MkParentSupportEdge fiber found parent)) =
  case trans (sym (rootAtEndpoint w upper fiber found)) parent of Refl impossible

public export
0 counterRuleActors : {first, end : CounterState} ->
  Transitions first end -> List (RuleTag, Nat)
counterRuleActors NoTransitions = []
counterRuleActors (MoreTransitions step rest) =
  (transitionTag step, transitionActor step) :: counterRuleActors rest

public export
counterCanonicalRules : RootActor -> RootActor -> List (RuleTag, Nat)
counterCanonicalRules first next = [(OInsertTag, 0), (OInsertTag, 1),
  (LBeginTag, rawActor first), (LFinishTag, rawActor first),
  (LBeginTag, rawActor next), (LFinishTag, rawActor next)]

public export
0 installedProfile : (n : Nat) -> {first, end : CounterState} ->
  Transitions first end -> List Bool
installedProfile n {first} NoTransitions = [installedAt @{counterNameEq} n first]
installedProfile n {first} (MoreTransitions step rest) =
  installedAt @{counterNameEq} n first :: installedProfile n rest

||| Printed canonical form, in this zero-registration instance. The two
||| histories of installedness witness maximal, nonclosing episodes; the
||| actual rule word puts both external inputs first and each episode's
||| rules contiguously. The empty support edge relation licenses either order.
public export
record CounterCanonical (end : CounterState) (trace : Transitions emptyRegistryStart end) where
  constructor MkCounterCanonical
  firstEpisode : RootActor
  secondEpisode : RootActor
  0 differentEpisodes : Not (rawActor firstEpisode = rawActor secondEpisode)
  0 supportIsSolution : SupportSolution @{counterNameEq} @{counterKeyEq} counterSupport end
  0 orderCoversSupport : (n : Nat) -> counterSupport n = True ->
    Elem n [rawActor firstEpisode, rawActor secondEpisode]
  0 orderOnlySupport : (n : Nat) -> Elem n [rawActor firstEpisode, rawActor secondEpisode] ->
    counterSupport n = True
  0 orderLinearizes : (lower, upper : Nat) -> SupportEdge counterNameEq end lower upper -> Void
  0 canonicalRules : counterRuleActors trace = counterCanonicalRules firstEpisode secondEpisode
  0 firstEpisodeInstalled : installedProfile (rawActor firstEpisode) trace = [False, False, False, True, True, True, True]
  0 secondEpisodeInstalled : installedProfile (rawActor secondEpisode) trace = [False, False, False, False, False, True, True]

0 canonicalAB : CounterCanonical (DPair.fst runAB) traceAB
canonicalAB = MkCounterCanonical A B (\case Refl impossible)
  (counterSolvesSupport Two) covers only (noSupportEdge Two) Refl Refl Refl
  where
    0 covers : (n : Nat) -> counterSupport n = True -> Elem n [0, 1]
    covers Z _ = Here
    covers (S Z) _ = There Here
    covers (S (S n)) Refl impossible
    0 only : (n : Nat) -> Elem n [0, 1] -> counterSupport n = True
    only Z _ = Refl
    only (S Z) _ = Refl
    only (S (S n)) Here impossible
    only (S (S n)) (There Here) impossible
    only (S (S n)) (There (There later)) = absurd later

0 canonicalBA : CounterCanonical (DPair.fst runBA) traceBA
canonicalBA = MkCounterCanonical B A (\case Refl impossible)
  (counterSolvesSupport One) covers only (noSupportEdge One) Refl Refl Refl
  where
    0 covers : (n : Nat) -> counterSupport n = True -> Elem n [1, 0]
    covers Z _ = There Here
    covers (S Z) _ = Here
    covers (S (S n)) Refl impossible
    0 only : (n : Nat) -> Elem n [1, 0] -> counterSupport n = True
    only Z _ = Refl
    only (S Z) _ = Refl
    only (S (S n)) Here impossible
    only (S (S n)) (There Here) impossible
    only (S (S n)) (There (There later)) = absurd later

0 canonicalRoster : (first, next : RootActor) -> (n : Nat) ->
  Elem n (map snd (counterCanonicalRules first next)) -> (actor : RootActor ** rawActor actor = n)
canonicalRoster first next _ Here = (A ** Refl)
canonicalRoster first next _ (There Here) = (B ** Refl)
canonicalRoster first next _ (There (There Here)) = (first ** Refl)
canonicalRoster first next _ (There (There (There Here))) = (first ** Refl)
canonicalRoster first next _ (There (There (There (There Here)))) = (next ** Refl)
canonicalRoster first next _ (There (There (There (There (There Here))))) = (next ** Refl)
canonicalRoster first next _ (There (There (There (There (There (There later)))))) = absurd later

||| Def. 60's family is indexed by the names the trace ever holds, not by
||| equality of effect functions. Here every recorded name is one of the two
||| original inserts, and the native occurrences are the two singleton stages.
public export
record PaperTraceFamily (end : CounterState) (trace : Transitions emptyRegistryStart end) where
  constructor MkPaperTraceFamily
  0 declarationA : OccursIn counterInsertA trace
  0 declarationB : OccursIn counterInsertB trace
  0 interpretedStages : NativeIteratorCorrespondence end trace
  0 noRegistration : (actor : RootActor) -> (state : CounterState) ->
    (registrationYieldTag (swapStep actor) = Nothing,
     registry (iteratorForward actor state) = registry state)
  0 actorAt : (n : Nat) -> Elem n (map snd (counterRuleActors trace)) ->
    (actor : RootActor ** rawActor actor = n)
  0 everyEffectWitnessed : (actor : RootActor) -> PaperEStar actor
  0 everyEffectConfined : (actor : RootActor) -> CounterConfinement actor
  0 everyLiftRecovers : (actor : RootActor) -> (old : CounterState -> CounterState) -> (state : CounterState) ->
    (iteratorUndo actor state (iteratorForward actor state) = state,
     (input : CounterState) -> old (iteratorUndo actor state (iteratorForward actor input)) = old input)
  0 pairwiseIndependent : (n, m : Nat) -> (seenN : Elem n (map snd (counterRuleActors trace))) ->
    (seenM : Elem m (map snd (counterRuleActors trace))) -> Not (n = m) ->
    PaperIndependent (DPair.fst (actorAt n seenN)) (DPair.fst (actorAt m seenM))

0 makeTraceFamily : {0 end : CounterState} -> {0 trace : Transitions emptyRegistryStart end} ->
  CounterCanonical end trace -> OccursIn counterInsertA trace -> OccursIn counterInsertB trace ->
  NativeIteratorCorrespondence end trace -> PaperTraceFamily end trace
makeTraceFamily {trace} canonical a b stages = MkPaperTraceFamily a b stages
  singletonDoesNotRegister roster swapEStar counterConfined paperSwapLiftRecovers
  (\n, m, seenN, seenM, _ => paperIndependence (DPair.fst (roster n seenN)) (DPair.fst (roster m seenM)))
  where
    0 roster : (n : Nat) -> Elem n (map snd (counterRuleActors trace)) ->
      (actor : RootActor ** rawActor actor = n)
    roster n seen = canonicalRoster (firstEpisode canonical) (secondEpisode canonical) n
      (replace {p = Elem n} (cong (map snd) (canonicalRules canonical)) seen)

public export
record PrintedRunHypotheses (end : CounterState) (trace : Transitions emptyRegistryStart end) where
  constructor MkPrintedRunHypotheses
  0 emptyStart : bindings (registry emptyRegistryStart) = []
  0 wellFormedHistory : EveryCut CounterWellFormed trace
  0 precedenceAcyclic : PrecedenceAcyclic counterNameEq end
  0 quiescent : quiet @{counterNameEq} @{counterKeyEq} end = True
  0 failureFree : EveryCut CounterClean trace
  0 provisionTotal : TraceComponentsTotal counterNameEq counterKeyEq trace
  0 uniqueRawNames : UniqueRawNameInsertions Nat Void Ambient Void NoValues counterNameEq counterKeyEq trace
  0 canonicalOrder : CounterCanonical end trace
  0 independentEffects : PaperTraceFamily end trace

public export
0 printedAB : PrintedRunHypotheses (DPair.fst runAB) (fst (DPair.snd runAB))
printedAB = MkPrintedRunHypotheses Refl (allCutsWellFormed traceAB alignedAB Refl)
  (counterPrecedenceAcyclic _) (fst (snd (DPair.snd runAB))) (allCutsClean traceAB)
  (counterProvisionsTotal traceAB) counterUniqueAB canonicalAB
  (makeTraceFamily canonicalAB OccursHere (OccursLater OccursHere) nativeAB)

public export
0 printedBA : PrintedRunHypotheses (DPair.fst runBA) (fst (DPair.snd runBA))
printedBA = MkPrintedRunHypotheses Refl (allCutsWellFormed traceBA alignedBA Refl)
  (counterPrecedenceAcyclic _) (fst (snd (DPair.snd runBA))) (allCutsClean traceBA)
  (counterProvisionsTotal traceBA) counterUniqueBA canonicalBA
  (makeTraceFamily canonicalBA OccursHere (OccursLater OccursHere) nativeBA)

||| The conclusion of Theorem 73(2), not the stronger production endpoint
||| relation: one Lemma-56 bijection must witness both paper observations.
public export
PrintedConclusion : CounterState -> CounterState -> Type
PrintedConclusion left right =
  (chi : NameBijection Nat ** (PaperSimeqBy chi left right, PaperApproxBy chi left right))

||| The instance of the printed universal claim on this host. Neither
||| TraceIndependent nor any exact-commutation premise is smuggled in.
public export
0 PrintedTheorem73Part2 : Type
PrintedTheorem73Part2 = {left, right : CounterState} ->
  {leftTrace : Transitions emptyRegistryStart left} ->
  {rightTrace : Transitions emptyRegistryStart right} ->
  PrintedRunHypotheses left leftTrace -> PrintedRunHypotheses right rightTrace ->
  SameOrchestrationModuloGenerated counterNameEq counterKeyEq leftTrace rightTrace ->
  PrintedConclusion left right

||| One refutation on the original AB and BA runs: every hypothesis applies
||| to those executions, and ≃ already holds at the identity while ≈ fails
||| at every possible renaming. The local swap exhibits the same obstruction.
public export
record Printed73Refutation where
  constructor RefutePrinted73
  0 abHypotheses : PrintedRunHypotheses (DPair.fst runAB) (fst (DPair.snd runAB))
  0 baHypotheses : PrintedRunHypotheses (DPair.fst runBA) (fst (DPair.snd runBA))
  0 sameOrchestration : SameOrchestrationModuloGenerated counterNameEq counterKeyEq
    (fst (DPair.snd runAB)) (fst (DPair.snd runBA))
  0 simeqAlready : PaperSimeqBy identityNameBijection (DPair.fst runAB) (DPair.fst runBA)
  0 approxImpossible : (chi : NameBijection Nat) ->
    PaperApproxBy chi (DPair.fst runAB) (DPair.fst runBA) -> Void
  0 localSwap : (AdjacentFinishes, Not SameAdjacentEndpoint)

public export
0 counterexampleToPrinted73Part2 : Printed73Refutation
counterexampleToPrinted73Part2 = RefutePrinted73 printedAB printedBA counterSameInputs
  counterSimeq counterNotApprox (adjacentFinishes, adjacentCannotKeepEndpoint adjacentFinishes)

public export
0 refutePrintedTheorem73Part2 : PrintedTheorem73Part2 -> Void
refutePrintedTheorem73Part2 theorem =
  case theorem {leftTrace = traceAB} {rightTrace = traceBA}
    (abHypotheses counterexampleToPrinted73Part2) (baHypotheses counterexampleToPrinted73Part2)
    (sameOrchestration counterexampleToPrinted73Part2) of
    (chi ** (_, exactEffects)) => approxImpossible counterexampleToPrinted73Part2 chi exactEffects
