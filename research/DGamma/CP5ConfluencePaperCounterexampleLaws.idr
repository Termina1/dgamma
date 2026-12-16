module DGamma.CP5ConfluencePaperCounterexampleLaws

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluencePaperCounterexample

%default total
%unbound_implicits off

||| Definition 33: lookup agreement includes both domain and values. With
||| K = Void even the choice of the per-key equivalence is vacuous.
public export
counterCoeffect : CounterState -> (k : Void) -> Maybe (NoValues k)
counterCoeffect state k = do
  n <- providerOf @{counterNameEq} @{counterKeyEq} k (registry state)
  valueFromProvider @{counterNameEq} @{counterKeyEq} n k (registry state)

||| Equation 53, specialized to this finite, zero-key host. A lookup also
||| observes presence. There is only one possible committed view and there
||| are no failed outcomes. Local accumulators have the same pointwise
||| coeffect observation: they do not edit the registry and have no keys to
||| change. A finite iterator's observations are its registration tags and
||| successive continuations (all our instances have one untagged step).
public export
record CounterControl where
  constructor ObserveControl
  parentControl : Parent Nat
  lifecycleControl : ControlObservation Nat
  declaresControl : List Void
  providesControl : List Void
  programControl : List (Maybe Nat)
  remainingControl : List (Maybe Nat)

controlsIn : Registry Nat Void NoValues Ambient Void -> Nat -> Maybe CounterControl
controlsIn fibers n = do
  fiber <- lookupFiber @{counterNameEq} n fibers
  let component = fiberComponent fiber
  let life = fiberLifecycle fiber
  pure (ObserveControl (fiberParent fiber)
    (MkControlObservation (retired fiber) (lifecycleShape life)
      (map viewProviders (committed life)))
    (dependencies (componentDependencies component))
    (dependencies (componentProvisions component))
    (map registrationYieldTag (componentProgram component))
    (case life of Reloading rest _ _ => map registrationYieldTag rest; _ => []))

public export
counterControls : CounterState -> Nat -> Maybe CounterControl
counterControls state = controlsIn (registry state)

public export
record PaperSimeq (left, right : CounterState) where
  constructor MkPaperSimeq
  0 coeffectsAgree : (k : Void) -> counterCoeffect left k = counterCoeffect right k
  0 controlsAgree : (n : Nat) -> counterControls left n = counterControls right n

public export
0 registrySimeq : {0 left, right : CounterState} -> SameRegistry left right -> PaperSimeq left right
registrySimeq same = MkPaperSimeq (\k => void k) (\n => cong (\fs => controlsIn fs n) same)

||| Definition 36 (33)–(34), using equation 53 at system states.
public export
PaperMapsAgree : (CounterState -> CounterState) -> (CounterState -> CounterState) -> Type
PaperMapsAgree f g = (state : CounterState) -> PaperSimeq (f state) (g state)

public export
PaperRespects : (CounterState -> CounterState) -> Type
PaperRespects f = (left, right : CounterState) -> PaperSimeq left right -> PaperSimeq (f left) (f right)

public export
0 paperSwapRespects : (actor : RootActor) -> PaperRespects (paperSwap actor)
paperSwapRespects actor (MkSystemState _ l) (MkSystemState _ r) agree =
  MkPaperSimeq (\k => void k) (controlsAgree agree)

public export
0 paperSwapExactInverse : (actor : RootActor) -> (state : CounterState) ->
  paperSwap actor (paperSwap actor state) = state
paperSwapExactInverse A (MkSystemState Zero fs) = Refl
paperSwapExactInverse A (MkSystemState One fs) = Refl
paperSwapExactInverse A (MkSystemState Two fs) = Refl
paperSwapExactInverse B (MkSystemState Zero fs) = Refl
paperSwapExactInverse B (MkSystemState One fs) = Refl
paperSwapExactInverse B (MkSystemState Two fs) = Refl

||| Section 3, Theorem 15: the original state and the old accumulator
||| (at every input, not just at this run's origin) are restored exactly.
public export
0 paperSwapLiftRecovers : (actor : RootActor) ->
  (old : CounterState -> CounterState) -> (state : CounterState) ->
  (paperSwap actor (paperSwap actor state) = state,
   (input : CounterState) -> old (paperSwap actor (paperSwap actor input)) = old input)
paperSwapLiftRecovers actor old state =
  (paperSwapExactInverse actor state, \input => cong old (paperSwapExactInverse actor input))

public export
iteratorForward : RootActor -> CounterState -> CounterState
iteratorForward actor state = case paperIterator actor state of
  (next, _, _) => next

public export
iteratorUndo : RootActor -> CounterState -> CounterState -> CounterState
iteratorUndo actor origin = fst (paperYield actor origin)

public export
iteratorRest : RootActor -> CounterState -> Maybe RootActor
iteratorRest actor origin = map (\never => void never) (snd (paperYield actor origin))

||| Definition 51 specialized to terminal iterators: Nothing is related only
||| to Nothing; the inverse still uses Definition 36 pointwise comparison.
public export
PaperYieldRelated : (CounterState -> CounterState, Maybe Void) ->
  (CounterState -> CounterState, Maybe Void) -> Type
PaperYieldRelated left right =
  (PaperMapsAgree (fst left) (fst right), snd left = snd right)

||| Definition 37 and the successful branch of Definition 51/49. The
||| recovery field is deliberately exact, stronger than the E* obligation.
public export
record PaperEStar (actor : RootActor) where
  constructor MkPaperEStar
  0 iteratorRespects : (left, right : CounterState) -> PaperSimeq left right ->
    (PaperSimeq (iteratorForward actor left) (iteratorForward actor right),
     PaperYieldRelated (paperYield actor left) (paperYield actor right))
  0 inverseRespects : (origin : CounterState) -> PaperRespects (iteratorUndo actor origin)
  0 exactRecovery : (origin : CounterState) ->
    iteratorUndo actor origin (iteratorForward actor origin) = origin

public export
0 swapEStar : (actor : RootActor) -> PaperEStar actor
swapEStar actor = MkPaperEStar
  (\left, right, agree => (paperSwapRespects actor left right agree,
    (\state => registrySimeq Refl, Refl)))
  (\_ => paperSwapRespects actor) (paperSwapExactInverse actor)

||| Def. 60 (54): inductive continuation closure. There is no reachable
||| successor of a singleton program, so AmbientMonoid generates precisely
||| the identity, its one forward, each yielded inverse, and their products.
public export
data PaperReachable : RootActor -> RootActor -> Type where
  AtRoot : {0 root : RootActor} -> PaperReachable root root
  ViaYield : {0 root, current, next : RootActor} -> PaperReachable root current -> (origin : CounterState) ->
    iteratorRest current origin = Just next -> PaperReachable root next

public export
0 paperReachSingleton : {0 root, current : RootActor} -> PaperReachable root current -> root = current
paperReachSingleton AtRoot = Refl
paperReachSingleton (ViaYield _ _ Refl) impossible

public export
0 forwardIsGenerator : (actor : RootActor) -> (state : CounterState) ->
  runAmbientMonoid (Forward {actor}) state = iteratorForward actor state
forwardIsGenerator actor state = Refl

public export
0 inverseIsGenerator : (actor : RootActor) -> (origin, state : CounterState) ->
  runAmbientMonoid (Yielded {actor} origin) state = iteratorUndo actor origin state
inverseIsGenerator actor origin state = Refl

||| Literal Definition 60, both halves of (55), including all origins and
||| reachable iterators in both directions. No ambient equality is requested.
public export
record PaperIndependent (left, right : RootActor) where
  constructor MkPaperIndependent
  0 commuteSimeq : (f : AmbientMonoid left) -> (g : AmbientMonoid right) ->
    PaperMapsAgree (runAmbientMonoid f . runAmbientMonoid g)
                   (runAmbientMonoid g . runAmbientMonoid f)
  0 stableLeftYield : (i : RootActor) -> PaperReachable left i ->
    (g : AmbientMonoid right) -> (origin : CounterState) ->
    PaperYieldRelated (paperYield i (runAmbientMonoid g origin)) (paperYield i origin)
  0 stableRightYield : (j : RootActor) -> PaperReachable right j ->
    (f : AmbientMonoid left) -> (origin : CounterState) ->
    PaperYieldRelated (paperYield j (runAmbientMonoid f origin)) (paperYield j origin)

public export
0 paperIndependence : (left, right : RootActor) -> PaperIndependent left right
paperIndependence left right = MkPaperIndependent
  (\f, g, origin => registrySimeq (paperMonoidsCommute f g origin))
  (\i, reaches, g, origin => sameYield i g origin)
  (\j, reaches, f, origin => sameYield j f origin)
  where
    0 sameYield : {foreignActor : RootActor} -> (i : RootActor) ->
      (g : AmbientMonoid foreignActor) -> (origin : CounterState) ->
      PaperYieldRelated (paperYield i (runAmbientMonoid g origin)) (paperYield i origin)
    sameYield i g origin = (\state => registrySimeq Refl, Refl)

renameParentControl : NameBijection Nat -> Parent Nat -> Parent Nat
renameParentControl chi Root = Root
renameParentControl chi (ChildOf n) = ChildOf (renameForward chi n)

renameLifecycleControl : NameBijection Nat -> ControlObservation Nat -> ControlObservation Nat
renameLifecycleControl chi (MkControlObservation flag shape view) =
  MkControlObservation flag shape (map (map (renameForward chi)) view)

public export
renameCounterControl : NameBijection Nat -> CounterControl -> CounterControl
renameCounterControl chi (ObserveControl parent life deps provision program rest) =
  ObserveControl (renameParentControl chi parent) (renameLifecycleControl chi life)
    deps provision program rest

||| Equation 53 after Lemma 56: look up the old binding at chi^-1(n),
||| applying chi exactly to its parent and its committed provider names.
public export
record PaperSimeqBy (chi : NameBijection Nat) (left, right : CounterState) where
  constructor MkPaperSimeqBy
  0 renamedCoeffectsAgree : (k : Void) -> counterCoeffect left k = counterCoeffect right k
  0 renamedControlsAgree : (n : Nat) ->
    map (renameCounterControl chi) (counterControls left (renameBackward chi n)) = counterControls right n

0 listMapIdentity : (names : List Nat) -> map Prelude.id names = names
listMapIdentity [] = Refl
listMapIdentity (name :: names) = cong (name ::) (listMapIdentity names)

0 renameLifecycleIdentity : (life : ControlObservation Nat) ->
  renameLifecycleControl identityNameBijection life = life
renameLifecycleIdentity (MkControlObservation flag shape Nothing) = Refl
renameLifecycleIdentity (MkControlObservation flag shape (Just names)) =
  cong (\ps => MkControlObservation flag shape (Just ps)) (listMapIdentity names)

0 renameControlIdentity : (control : CounterControl) ->
  renameCounterControl identityNameBijection control = control
renameControlIdentity (ObserveControl Root life d p e rest) =
  cong (\l => ObserveControl Root l d p e rest) (renameLifecycleIdentity life)
renameControlIdentity (ObserveControl (ChildOf n) life d p e rest) =
  cong (\l => ObserveControl (ChildOf n) l d p e rest) (renameLifecycleIdentity life)

0 renameLookupIdentity : (found : Maybe CounterControl) ->
  map (renameCounterControl identityNameBijection) found = found
renameLookupIdentity Nothing = Refl
renameLookupIdentity (Just control) = cong Just (renameControlIdentity control)

public export
0 identitySimeqBy : {0 left, right : CounterState} ->
  PaperSimeq left right -> PaperSimeqBy identityNameBijection left right
identitySimeqBy {left} agree = MkPaperSimeqBy (coeffectsAgree agree)
  (\n => trans (renameLookupIdentity (counterControls left n)) (controlsAgree agree n))

public export
0 counterSimeq : PaperSimeqBy identityNameBijection (DPair.fst runAB) (DPair.fst runBA)
counterSimeq = identitySimeqBy (registrySimeq counterSameRegistry)
