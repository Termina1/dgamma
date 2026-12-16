module DGamma.CP5ConfluencePaperCounterexample

import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.Unified
import Data.Maybe
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
data Ambient = Zero | One | Two

public export
data RootActor = A | B

public export
swapAmbient : RootActor -> Ambient -> Ambient
swapAmbient A Zero = One
swapAmbient A One = Zero
swapAmbient A Two = Two
swapAmbient B Zero = Zero
swapAmbient B One = Two
swapAmbient B Two = One

0 swapInvolution : (actor : RootActor) -> (w : Ambient) ->
  swapAmbient actor (swapAmbient actor w) = w
swapInvolution A Zero = Refl
swapInvolution A One = Refl
swapInvolution A Two = Refl
swapInvolution B Zero = Refl
swapInvolution B One = Refl
swapInvolution B Two = Refl

public export
DecEq Void where
  decEq v _ impossible

public export
counterNameEq : DecEq Nat
counterNameEq = %search

public export
counterKeyEq : DecEq Void
counterKeyEq = %search

public export
NoValues : Void -> Type
NoValues _ = Unit

public export
noKeys : CoeffectSpec Void
noKeys = MkCoeffectSpec [] UniqueNil

public export
CounterState : Type
CounterState = SystemState Nat Void NoValues Ambient Void

public export
CounterLocal : Type
CounterLocal = LocalState Void NoValues Ambient noKeys

public export
localSwap : RootActor -> CounterLocal -> CounterLocal
localSwap actor (MkLocalState w table) = MkLocalState (swapAmbient actor w) table

public export
runSwap : RootActor -> DepValues Void NoValues [] -> CounterLocal ->
  Either Void (CounterLocal, CounterLocal -> CounterLocal)
runSwap actor NoDepValues local = Right (localSwap actor local, localSwap actor)

0 doubledSwap : (actor : RootActor) -> (local : CounterLocal) ->
  localSwap actor (localSwap actor local) = local
doubledSwap actor (MkLocalState w table) =
  cong (\ambient => MkLocalState ambient table) (swapInvolution actor w)

0 rightInjective : {x, y : (CounterLocal, CounterLocal -> CounterLocal)} ->
  Right {a = Void} x = Right {a = Void} y -> x = y
rightInjective Refl = Refl

0 swapWitness : {auto keyEq : DecEq Void} -> (actor : RootActor) ->
  (caps : DepValues Void NoValues []) -> (before, after : CounterLocal) ->
  (undo : CounterLocal -> CounterLocal) ->
  runSwap actor caps before = Right (after, undo) ->
  normalizeLocal @{keyEq} noKeys before = before ->
  undo (normalizeLocal @{keyEq} noKeys after) = before
swapWitness @{keyEq} actor NoDepValues (MkLocalState w table) after undo ran canonical =
  case rightInjective ran of
    Refl => trans (cong (localSwap actor) (cong (localSwap actor) canonical))
                  (doubledSwap actor (MkLocalState w table))

public export
swapStep : RootActor -> StepEffect Void NoValues Ambient Void [] noKeys
swapStep actor = MkStepEffect Nothing (runSwap actor) (swapWitness actor)

public export
swapComponent : RootActor -> Component Void NoValues Ambient Void
swapComponent actor = MkComponent noKeys noKeys [swapStep actor]

||| Equality of registries implies paper ≃ (Defs. 33 and 53). In particular
||| this preserves every control, every table, and every committed view, but
||| says nothing about the ambient state.
public export
SameRegistry : CounterState -> CounterState -> Type
SameRegistry left right = registry left = registry right

public export
paperSwap : RootActor -> CounterState -> CounterState
paperSwap actor (MkSystemState w fibers) = MkSystemState (swapAmbient actor w) fibers

||| Def. 60, (54): there is one reachable iterator and its forward and
||| every yielded inverse are the same map. Yielded retains the origin only
||| to make the quantification over all yielded inverses explicit.
public export
data AmbientMonoid : RootActor -> Type where
  Identity : {actor : RootActor} -> AmbientMonoid actor
  Forward : {actor : RootActor} -> AmbientMonoid actor
  Yielded : {actor : RootActor} -> (0 origin : CounterState) -> AmbientMonoid actor
  Compose : {actor : RootActor} -> AmbientMonoid actor -> AmbientMonoid actor -> AmbientMonoid actor

public export
runAmbientMonoid : {actor : RootActor} -> AmbientMonoid actor -> CounterState -> CounterState
runAmbientMonoid Identity state = state
runAmbientMonoid {actor} Forward state = paperSwap actor state
runAmbientMonoid {actor} (Yielded _) state = paperSwap actor state
runAmbientMonoid (Compose after before) state =
  runAmbientMonoid after (runAmbientMonoid before state)

0 sameRegistrySwap : (actor : RootActor) -> (state : CounterState) ->
  SameRegistry (paperSwap actor state) state
sameRegistrySwap actor (MkSystemState w fibers) = Refl

0 sameRegistryMonoid : {actor : RootActor} -> (word : AmbientMonoid actor) ->
  (state : CounterState) -> SameRegistry (runAmbientMonoid word state) state
sameRegistryMonoid Identity state = Refl
sameRegistryMonoid {actor} Forward state = sameRegistrySwap actor state
sameRegistryMonoid {actor} (Yielded _) state = sameRegistrySwap actor state
sameRegistryMonoid (Compose after before) state =
  trans (sameRegistryMonoid after (runAmbientMonoid before state))
        (sameRegistryMonoid before state)

||| Def. 60, (55), first clause: all monoid elements commute even at the
||| stronger observation of identical registries, for every input state.
public export
0 paperMonoidsCommute : {left, right : RootActor} ->
  (f : AmbientMonoid left) -> (g : AmbientMonoid right) -> (state : CounterState) ->
  SameRegistry (runAmbientMonoid f (runAmbientMonoid g state))
    (runAmbientMonoid g (runAmbientMonoid f state))
paperMonoidsCommute f g state =
  trans (trans (sameRegistryMonoid f (runAmbientMonoid g state))
               (sameRegistryMonoid g state))
        (sym (trans (sameRegistryMonoid g (runAmbientMonoid f state))
                    (sameRegistryMonoid f state)))
public export
paperIterator : RootActor -> CounterState ->
  (CounterState, (CounterState -> CounterState), Maybe Void)
paperIterator actor state = (paperSwap actor state, paperSwap actor, Nothing)

public export
paperYield : RootActor -> CounterState -> ((CounterState -> CounterState), Maybe Void)
paperYield actor state = case paperIterator actor state of
  (_, undo, rest) => (undo, rest)

||| Def. 60, (55), second clause: identical inverse and no continuation at
||| every state, hence also after every foreign word, in both directions.
public export
0 paperYieldsStable : {foreignActor : RootActor} -> (actor : RootActor) ->
  (g : AmbientMonoid foreignActor) -> (state : CounterState) ->
  paperYield actor (runAmbientMonoid g state) = paperYield actor state
paperYieldsStable actor g state = Refl

public export
emptyRegistryStart : CounterState
emptyRegistryStart = MkSystemState Zero emptyContext

||| Explicit cuts keep the checker from normalizing two complete traces in
||| a single equality of proof-bearing registries.
public export
data CounterPhase = Fresh | Begun | Finished

public export
counterFiber : RootActor -> CounterPhase -> Fiber Nat Void NoValues Ambient Void
counterFiber actor Fresh = freshFiber (swapComponent actor) Root
counterFiber actor Begun = MkFiber (swapComponent actor) Root False emptyOwned
  (Reloading (componentProgram (swapComponent actor)) id EmptyView)
counterFiber actor Finished = MkFiber (swapComponent actor) Root False
  (restrictOwnedPreservingOrder @{counterKeyEq} noKeys emptyContext)
  (Active (pushLocalUndo @{counterKeyEq} noKeys id (localSwap actor)) EmptyView)

public export
counterRootA : CounterState
counterRootA = MkSystemState Zero (insertBinding @{counterNameEq} 0 (counterFiber A Fresh) emptyContext Refl)

public export
0 counterUniqueKeys : UniqueKeys {key = Nat} [1, 0]
counterUniqueKeys = uniqueBindings (insertBinding @{counterNameEq}
  1 (counterFiber B Fresh) (registry counterRootA) Refl)

public export
counterCut : Ambient -> CounterPhase -> CounterPhase -> CounterState
counterCut w a b = MkSystemState w (MkCoeffectContext
  [Bind 1 (counterFiber B b), Bind 0 (counterFiber A a)] counterUniqueKeys)

public export
0 counterInsertA : Transition emptyRegistryStart counterRootA
counterInsertA = Fired counterNameEq counterKeyEq (OInsert 0 Root (swapComponent A)) OInsertTag Refl

public export
0 counterInsertB : Transition counterRootA (counterCut Zero Fresh Fresh)
counterInsertB = Fired counterNameEq counterKeyEq (OInsert 1 Root (swapComponent B)) OInsertTag Refl

public export
0 counterBeginA : (w : Ambient) -> (b : CounterPhase) ->
  checkedApplyAction @{counterNameEq} @{counterKeyEq} (LBegin 0) (counterCut w Fresh b) =
  Just (LBeginTag, counterCut w Begun b)
counterBeginA w Fresh = Refl
counterBeginA w Begun = Refl
counterBeginA w Finished = Refl

public export
0 counterBeginB : (w : Ambient) -> (a : CounterPhase) ->
  checkedApplyAction @{counterNameEq} @{counterKeyEq} (LBegin 1) (counterCut w a Fresh) =
  Just (LBeginTag, counterCut w a Begun)
counterBeginB w Fresh = Refl
counterBeginB w Begun = Refl
counterBeginB w Finished = Refl

public export
0 counterFinishA : (w : Ambient) -> (b : CounterPhase) ->
  checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance 0) (counterCut w Begun b) =
  Just (LFinishTag, counterCut (swapAmbient A w) Finished b)
counterFinishA w Fresh = Refl
counterFinishA w Begun = Refl
counterFinishA w Finished = Refl

public export
0 counterFinishB : (w : Ambient) -> (a : CounterPhase) ->
  checkedApplyAction @{counterNameEq} @{counterKeyEq} (LAdvance 1) (counterCut w a Begun) =
  Just (LFinishTag, counterCut (swapAmbient B w) a Finished)
counterFinishB w Fresh = Refl
counterFinishB w Begun = Refl
counterFinishB w Finished = Refl

public export
CounterAction : Type
CounterAction = Action Nat Void NoValues Ambient Void

public export
rawActor : RootActor -> Nat
rawActor A = 0
rawActor B = 1

public export
canonicalWord : RootActor -> RootActor -> List CounterAction
canonicalWord first next =
  [OInsert 0 Root (swapComponent A), OInsert 1 Root (swapComponent B),
   LBegin (rawActor first), LAdvance (rawActor first),
   LBegin (rawActor next), LAdvance (rawActor next)]

public export
runCounterWord : (word : List CounterAction) -> (before : CounterState) ->
  Maybe (after : CounterState ** Transitions before after)
runCounterWord [] before = Just (before ** NoTransitions)
runCounterWord (action :: rest) before = do
  step <- fire %search %search action before
  (end ** tail) <- runCounterWord rest (transitionAfter step)
  Just (end ** MoreTransitions (checkedTransition step) tail)

public export
CounterEndpointFacts : (end : CounterState) -> Ambient -> Type
CounterEndpointFacts end expected =
  (quiet end = True, noFailedFibers end = True, worldState end = expected)

public export
CounterRun : (initial : CounterState) -> Ambient -> Type
CounterRun initial expected =
  (end : CounterState ** (Transitions initial end, CounterEndpointFacts end expected))

observeRun : {a : Type} -> {initial : CounterState} -> (CounterState -> a) ->
  Maybe (end : CounterState ** Transitions initial end) -> Maybe a
observeRun observe Nothing = Nothing
observeRun observe (Just (end ** _)) = Just (observe end)

0 observedRun : {initial : CounterState} -> {expected : Ambient} ->
  (computed : Maybe (end : CounterState ** Transitions initial end)) ->
  observeRun quiet computed = Just True ->
  observeRun noFailedFibers computed = Just True ->
  observeRun worldState computed = Just expected -> CounterRun initial expected
observedRun Nothing Refl quiet clean impossible
observedRun (Just (end ** steps)) quiet clean ambient =
  (end ** (steps, (justInjective quiet, justInjective clean, justInjective ambient)))
  where
    0 justInjective : {a : Type} -> {x, y : a} -> Just x = Just y -> x = y
    justInjective Refl = Refl

||| Native, already canonical: same two external insertions, then one
||| complete episode per actor in the indicated order, no generated names.
public export
0 ambientAB : observeRun worldState (runCounterWord (canonicalWord A B) emptyRegistryStart) = Just Two
ambientAB = Refl

0 quietAB : observeRun quiet (runCounterWord (canonicalWord A B) emptyRegistryStart) = Just True
quietAB = Refl

0 cleanAB : observeRun noFailedFibers (runCounterWord (canonicalWord A B) emptyRegistryStart) = Just True
cleanAB = Refl

public export
0 traceAB : Transitions emptyRegistryStart (counterCut Two Finished Finished)
traceAB = MoreTransitions counterInsertA $ MoreTransitions counterInsertB $
  MoreTransitions (Fired counterNameEq counterKeyEq (LBegin 0) LBeginTag (counterBeginA Zero Fresh)) $
  MoreTransitions (Fired counterNameEq counterKeyEq (LAdvance 0) LFinishTag (counterFinishA Zero Fresh)) $
  MoreTransitions (Fired counterNameEq counterKeyEq (LBegin 1) LBeginTag (counterBeginB One Finished)) $
  MoreTransitions (Fired counterNameEq counterKeyEq (LAdvance 1) LFinishTag (counterFinishB One Finished)) NoTransitions

public export
0 runAB : CounterRun emptyRegistryStart Two
runAB = (counterCut Two Finished Finished ** (traceAB, (Refl, Refl, Refl)))

0 ambientBA : observeRun worldState (runCounterWord (canonicalWord B A) emptyRegistryStart) = Just One
ambientBA = Refl

0 quietBA : observeRun quiet (runCounterWord (canonicalWord B A) emptyRegistryStart) = Just True
quietBA = Refl

0 cleanBA : observeRun noFailedFibers (runCounterWord (canonicalWord B A) emptyRegistryStart) = Just True
cleanBA = Refl

public export
0 traceBA : Transitions emptyRegistryStart (counterCut One Finished Finished)
traceBA = MoreTransitions counterInsertA $ MoreTransitions counterInsertB $
  MoreTransitions (Fired counterNameEq counterKeyEq (LBegin 1) LBeginTag (counterBeginB Zero Fresh)) $
  MoreTransitions (Fired counterNameEq counterKeyEq (LAdvance 1) LFinishTag (counterFinishB Zero Fresh)) $
  MoreTransitions (Fired counterNameEq counterKeyEq (LBegin 0) LBeginTag (counterBeginA Zero Finished)) $
  MoreTransitions (Fired counterNameEq counterKeyEq (LAdvance 0) LFinishTag (counterFinishA Zero Finished)) NoTransitions

public export
0 runBA : CounterRun emptyRegistryStart One
runBA = (counterCut One Finished Finished ** (traceBA, (Refl, Refl, Refl)))

export
0 counterSameRegistry : SameRegistry (DPair.fst runAB) (DPair.fst runBA)
counterSameRegistry = Refl

0 distinctAmbient : Not (Two = One)
distinctAmbient Refl impossible

||| The contradiction uses only the ambient observation of ≈ (§4.4, lines
||| 1664–1667). Lemma 56 never changes ambient state. There are no omitted
||| generations, and the argument still applies if the endpoint relation
||| allows vestigial omissions.
public export
0 exactAmbientImpossible : {left, right : CounterState} ->
  CounterEndpointFacts left Two -> CounterEndpointFacts right One ->
  Not (worldState left = worldState right)
exactAmbientImpossible (_, _, lWorld) (_, _, rWorld) exact =
  distinctAmbient (trans (sym lWorld) (trans exact rWorld))

public export
0 noCanonicalRenaming : (renaming : NameBijection Nat) ->
  Not (SystemEquivalentByRenaming Nat Void Ambient Void NoValues %search %search
    renaming (DPair.fst runAB) (DPair.fst runBA))
noCanonicalRenaming renaming related =
  exactAmbientImpossible {left = DPair.fst runAB} {right = DPair.fst runBA}
    (snd (DPair.snd runAB)) (snd (DPair.snd runBA)) (renamedAmbient related)

public export
0 counterActions : {initial, end : CounterState} ->
  Transitions initial end -> List CounterAction
counterActions NoTransitions = []
counterActions (MoreTransitions step rest) = transitionAction step :: counterActions rest

export
0 wordAB : counterActions (fst (DPair.snd runAB)) = canonicalWord A B
wordAB = Refl

export
0 wordBA : counterActions (fst (DPair.snd runBA)) = canonicalWord B A
wordBA = Refl

public export
0 scanInput : {initial, end : CounterState} -> Nat -> RegistrationIndexState Nat ->
  Transitions initial end -> RegistrationIndexState Nat
scanInput ordinal index NoTransitions = index
scanInput ordinal index (MoreTransitions step rest) =
  scanInput (S ordinal) (advanceRegistrationIndex @{counterNameEq} ordinal (transitionAction step) index) rest

export
0 sameCurrentNames :
  indexedLiveGenerations (scanInput 0 DGamma.CP3.emptyRegistrationIndex (fst (DPair.snd runAB))) =
  indexedLiveGenerations (scanInput 0 DGamma.CP3.emptyRegistrationIndex (fst (DPair.snd runBA)))
sameCurrentNames = Refl
