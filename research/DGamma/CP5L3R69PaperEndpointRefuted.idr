module DGamma.CP5L3R69PaperEndpointRefuted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Unified
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

-- Paper Def. 47 (1315–1325): the root's sole iteration registers the fixed
-- plugin; its inverse retires that plugin. The host spells out these two
-- registry edits immediately before L-Finish and L-Unload, respectively.
-- Neither of these edits is a separate orchestrator input to the paper trace
-- (compare the distinction at 2362–2363).
--
-- Use a catalog containing just the registrar and the plugin. No component
-- provides True, so the plugin can never begin. Its iterator always raises:
-- this makes provision totality component-level, even at hypothetical
-- capabilities not supplied by this catalog (Defs. 49, 69). The trace itself
-- never raises. The plugin contributes no successful generators to (54).
--
-- This refutes the exact original-endpoint reading of Thm. 73(2) (2306–2307,
-- 2351–2365) with Def. 53's control equality (1662–1672). It does not refute
-- comparing the *canonical* tapes or a quotient that discards ghost entries:
-- the plugin is vestigial by Lemma 57 (1783–1793).

public export
PaperState : Type
PaperState = SystemState Nat Bool (const Unit) Unit Unit

public export
PaperAction : Type
PaperAction = Action Nat Bool (const Unit) Unit Unit

public export
paperEmpty : PaperState
paperEmpty = MkSystemState () emptyContext

public export
pluginDependencies : CoeffectSpec Bool
pluginDependencies = MkCoeffectSpec [True] (UniqueCons uninhabited UniqueNil)

public export
pluginProvisions : CoeffectSpec Bool
pluginProvisions = MkCoeffectSpec [False] (UniqueCons uninhabited UniqueNil)

public export
pluginStep : StepEffect Bool (const Unit) Unit Unit [True] pluginProvisions
pluginStep = MkStepEffect (Just 0) (\_, _ => Left ()) (\_, _, _, _, success, _ =>
  case success of Refl impossible)

public export
plugin : Component Bool (const Unit) Unit Unit
plugin = MkComponent pluginDependencies pluginProvisions [pluginStep]

identityStep : Maybe Nat -> StepEffect Bool (const Unit) Unit Unit [] emptySpec
identityStep label = MkStepEffect label (\NoDepValues, before => Right (before, id))
  (\NoDepValues, before, after, inverse, returned, canonical =>
    replace {p = \outcome => case outcome of
      Left _ => Unit
      Right (next, undo) => undo (normalizeLocal emptySpec next) = before}
      returned canonical)

public export
registrarStep : StepEffect Bool (const Unit) Unit Unit [] emptySpec
registrarStep = identityStep (Just 0)

public export
registrar : Component Bool (const Unit) Unit Unit
registrar = MkComponent emptySpec emptySpec [registrarStep]


data PaperMove : Type where
  External : PaperAction -> PaperMove
  BeginRoot : PaperMove
  FinishAndRegister : PaperMove
  LeaveRoot : PaperMove
  UnloadAndRetire : PaperMove

expand : PaperMove -> List PaperAction
expand (External action) = [action]
expand BeginRoot = [LBegin 0]
expand FinishAndRegister = [OInsert 1 (ChildOf 0) plugin, LAdvance 0]
expand LeaveRoot = [LLeave 0]
expand UnloadAndRetire = [ORetire 1, LUnload 0]

inputs : List PaperMove -> List PaperAction
inputs [] = []
inputs (External action :: rest) = action :: inputs rest
inputs (_ :: rest) = inputs rest

shortSteps : List PaperMove
shortSteps = [External (OInsert 0 Root registrar), External (ORetire 0)]

longSteps : List PaperMove
longSteps = [External (OInsert 0 Root registrar), BeginRoot, FinishAndRegister,
  External (ORetire 0), LeaveRoot, UnloadAndRetire]

public export
paperInput : List PaperAction
paperInput = [OInsert 0 Root registrar, ORetire 0]

0 samePaperInputs : (inputs longSteps = paperInput, inputs shortSteps = paperInput)
samePaperInputs = (Refl, Refl)

public export
paperLongExpansion : List PaperAction
paperLongExpansion = concatMap expand longSteps

native : (start : PaperState) -> List PaperAction ->
  Maybe (end : PaperState ** Transitions start end)
native start [] = Just (start ** NoTransitions)
native start (action :: rest) = observe (checkedApplyAction action start) Refl
  where
    observe : (result : Maybe (RuleTag, PaperState)) ->
      (0 exact : checkedApplyAction action start = result) ->
      Maybe (end : PaperState ** Transitions start end)
    observe Nothing _ = Nothing
    observe (Just (tag, middle)) exact =
      case native middle rest of
        Nothing => Nothing
        Just (end ** tail) => Just (end ** MoreTransitions
          (Fired (the (DecEq Nat) %search) (the (DecEq Bool) %search) action tag exact) tail)

accept : {0 a : Type} -> (result : Maybe a) -> (0 success : isJust result = True) -> a
accept Nothing Refl impossible
accept (Just actual) _ = actual

public export
paperShortRun : (end : PaperState ** Transitions paperEmpty end)
paperShortRun = accept (native paperEmpty (concatMap expand shortSteps)) Refl

public export
paperLongRun : (end : PaperState ** Transitions paperEmpty end)
paperLongRun = accept (native paperEmpty paperLongExpansion) Refl

public export
0 paperEndpointHealth :
  ( wellFormed (DPair.fst paperLongRun) = True
  , wellFormed (DPair.fst paperShortRun) = True
  , quiet (DPair.fst paperLongRun) = True
  , quiet (DPair.fst paperShortRun) = True
  , noFailedFibers (DPair.fst paperLongRun) = True
  , noFailedFibers (DPair.fst paperShortRun) = True )
paperEndpointHealth = (Refl, Refl, Refl, Refl, Refl, Refl)

||| Def. 53 (eq. 53) retains domain under any Lemma 56 bijection. The
||| child exists on the long schedule; the only possible present peer on
||| the short schedule is a root, not a child, even if roots can be renamed.
public export
0 paperEndpointRefuted : (raw : NameBijection Nat) ->
  SystemEquivalentByRenaming Nat Bool Unit Unit (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Bool) %search) raw
    (DPair.fst paperLongRun) (DPair.fst paperShortRun) -> Void
paperEndpointRefuted raw related = reject (renameForward raw 1) (renamedControls related 1)
  where
    0 reject : (rightName : Nat) -> MaybeFiberRelatedBy raw
      (lookupFiber {key = Bool} {value = const Unit} {world = Unit} {error = Unit}
        @{the (DecEq Nat) %search} 1 (registry (DPair.fst paperLongRun)))
      (lookupFiber {key = Bool} {value = const Unit} {world = Unit} {error = Unit}
        @{the (DecEq Nat) %search} rightName (registry (DPair.fst paperShortRun))) -> Void
    reject Z (RenamedPresent _) impossible
    reject (S _) (RenamedPresent _) impossible

||| The difference is visible to an actual future orchestration command,
||| not just to an inspector of registry cardinality. A root at the unused
||| name 2 can claim False only on the short branch. Renaming cannot change
||| which keys are occupied. This is precisely Lemma 57(2)'s key exception.
public export
0 paperFutureInputDistinguishes :
  ( checkedApplyAction (OInsert 2 Root plugin) (DPair.fst paperLongRun) = Nothing
  , isJust (checkedApplyAction (OInsert 2 Root plugin) (DPair.fst paperShortRun)) = True )
paperFutureInputDistinguishes = (Refl, Refl)

birthNames : {0 start, end : PaperState} -> Transitions start end -> List Nat
birthNames NoTransitions = []
birthNames (MoreTransitions (Fired nameEq keyEq action tag checked) rest) = case action of
  OInsert actor _ _ => actor :: birthNames rest
  _ => birthNames rest

||| Includes the registration inside L-Finish, not just the input births.
public export
0 paperUniqueBirths :
  ( UniqueKeys (birthNames (DPair.snd paperLongRun))
  , UniqueKeys (birthNames (DPair.snd paperShortRun)) )
paperUniqueBirths =
  (UniqueCons noZero (UniqueCons uninhabited UniqueNil), UniqueCons uninhabited UniqueNil)
  where
    0 noZero : Elem (the Nat 0) [1] -> Void
    noZero Here impossible
    noZero (There later) = uninhabited later

-- A second paper obstruction, independent of comparing original vestiges:
-- the registrar's episode stays OPEN. Its child C is explicitly retired and
-- removed while inactive, then an external root P reserves C's former key.
-- P is also retired, but not removed, so it still reserves the key. Neither
-- endpoint entry is a withdrawn birth.
-- Def. 47's inverse for C is not run anywhere in this trace.

public export
paperOpenExpansion : List PaperAction
paperOpenExpansion =
  [ OInsert 0 Root registrar, LBegin 0, OInsert 1 (ChildOf 0) plugin, LAdvance 0,
    ORetire 1, ORemove 1, OInsert 2 Root plugin, ORetire 2 ]

public export
paperOpenRun : (end : PaperState ** Transitions paperEmpty end)
paperOpenRun = accept (native paperEmpty paperOpenExpansion) Refl

public export
0 paperOpenHealth :
  ( wellFormed (DPair.fst paperOpenRun) = True
  , quiet (DPair.fst paperOpenRun) = True
  , noFailedFibers (DPair.fst paperOpenRun) = True
  , isSupported 0 (DPair.fst paperOpenRun) = True
  , isSupported 2 (DPair.fst paperOpenRun) = False
  , UniqueKeys (birthNames (DPair.snd paperOpenRun)) )
paperOpenHealth = (Refl, Refl, Refl, Refl, Refl, UniqueCons noZero (UniqueCons noOne (UniqueCons uninhabited UniqueNil)))
  where
    0 noZero : Elem (the Nat 0) [1, 2] -> Void
    noZero (There (There later)) = uninhabited later

    0 noOne : Elem (the Nat 1) [2] -> Void
    noOne (There later) = uninhabited later

rootFrontRun : (end : PaperState ** Transitions paperEmpty end)
rootFrontRun = accept (native paperEmpty
  [OInsert 0 Root registrar, OInsert 2 Root plugin, ORetire 2, LBegin 0]) Refl

||| Theorem 73(1), lines 2303–2305: moving orchestration on roots before all
||| lifecycle steps forces this cut before the open registrar can finish.
||| No operations on C can run before its birth. Even if its O-Retire and
||| O-Remove are simply dropped, P is still resident at the cut, so every
||| possible name for C fails O-Insert's disjoint-provision premise (1281).
||| A Lemma 56 renaming substitutes names, not the reserved provision key.
public export
0 paperRootFrontRegistrationBlocked : (candidate : Nat) ->
  checkedApplyAction (OInsert candidate (ChildOf 0) plugin) (DPair.fst rootFrontRun) = Nothing
paperRootFrontRegistrationBlocked candidate = Refl

-- The open trace uses Registrar and Plugin. Marker is a separate,
-- inert component used only in the literal Lemma 71(2) example. The
-- paper iterator for Registrar is the Def. 47 registration, not the
-- identity StepEffect used for its host-local part.
public export
data Catalog = Registrar | Plugin | Marker

public export
componentOf : Catalog -> Component Bool (const Unit) Unit Unit
componentOf Registrar = registrar
componentOf Plugin = plugin
componentOf Marker = MkComponent emptySpec emptySpec [identityStep Nothing]

public export
catalogTerminal : (c : Catalog) -> StepEffect Bool (const Unit) Unit Unit
  (dependencies (componentDependencies (componentOf c))) (componentProvisions (componentOf c))
catalogTerminal Registrar = registrarStep
catalogTerminal Plugin = pluginStep
catalogTerminal Marker = identityStep Nothing

public export
0 catalogHasSoleIteration : (c : Catalog) -> componentProgram (componentOf c) = [catalogTerminal c]
catalogHasSoleIteration Registrar = Refl
catalogHasSoleIteration Plugin = Refl
catalogHasSoleIteration Marker = Refl

||| Def. 69 (2214–2220), quantified over the inputs to the terminal
||| iteration itself. Foreign interleavings can supply arbitrary capabilities
||| and tables here. Each program has one iteration, and the Def. 47
||| registration in Registrar writes no provision table of its own.
public export
TerminalProvisionTotal : Catalog -> Type
TerminalProvisionTotal c =
  (capability : DepValues Bool (const Unit) (dependencies (componentDependencies (componentOf c)))) ->
  (before, afterState : LocalState Bool (const Unit) Unit (componentProvisions (componentOf c))) ->
  (undo : LocalState Bool (const Unit) Unit (componentProvisions (componentOf c)) ->
          LocalState Bool (const Unit) Unit (componentProvisions (componentOf c))) ->
  runStepEffect (catalogTerminal c) capability before = Right (afterState, undo) ->
  (k : Bool) -> Elem k (dependencies (componentProvisions (componentOf c))) ->
  isJust (lookupBinding k (ownedValues (localTable afterState))) = True

public export
0 catalogProvisionTotal : (c : Catalog) -> TerminalProvisionTotal c
catalogProvisionTotal Registrar _ _ _ _ _ _ absent = void (uninhabited absent)
catalogProvisionTotal Plugin _ _ _ _ success _ _ = case success of Refl impossible
catalogProvisionTotal Marker _ _ _ _ _ _ absent = void (uninhabited absent)

public export
data AtomIterator = RegistersPlugin Nat | Raises | PureIteration

public export
iteratorFor : Nat -> Catalog -> AtomIterator
iteratorFor n Registrar = RegistersPlugin n
iteratorFor n Plugin = Raises
iteratorFor n Marker = PureIteration

-- Snapshot helper for concrete native cuts only; not a Def. 60 generator.
public export
extendMap : PaperAction -> PaperState -> PaperState
extendMap action before = case checkedApplyAction action before of
  Nothing => before
  Just (_, afterState) => afterState

public export
StateMap : Type
StateMap = PartialMap PaperState

public export
record Iteration where
  constructor Yielded
  forwardState : PaperState
  yieldedInverse : StateMap
  continuation : Maybe AtomIterator

public export
retireRegistered : Nat -> StateMap
retireRegistered drawn probe = map snd (applyAction (ORetire drawn) probe)

registrationResult : Nat -> Maybe (RuleTag, PaperState) -> Either Unit Iteration
registrationResult _ Nothing = Left ()
registrationResult drawn (Just (_, afterState)) =
  Right (Yielded afterState (retireRegistered drawn) Nothing)

||| Each supplied `drawn` is one resolution of Def. 47's name choice.
||| O-Insert checks parent presence, disjoint provisions and freshness. A
||| disabled draw (as with a raising stage) yields no forward or inverse.
public export
iterateAt : AtomIterator -> Nat -> PaperState -> Either Unit Iteration
iterateAt (RegistersPlugin parent) drawn before = registrationResult drawn
  (applyAction (OInsert drawn (ChildOf parent) plugin) before)
iterateAt Raises _ _ = Left ()
iterateAt PureIteration _ before = Right (Yielded before partialIdentity Nothing)

||| Least continuation closure (Def. 60, (54)).
public export
data IteratorReach : AtomIterator -> AtomIterator -> Type where
  StartIterator : {0 root : AtomIterator} -> IteratorReach root root
  FollowIterator : {0 root, current, next : AtomIterator} ->
    {0 afterState : PaperState} -> {0 undo : StateMap} -> IteratorReach root current ->
    (drawn : Nat) -> (before : PaperState) ->
    iterateAt current drawn before = Right (Yielded afterState undo (Just next)) ->
    IteratorReach root next

0 registrationTerminal : (drawn : Nat) -> (applied : Maybe (RuleTag, PaperState)) ->
  {0 afterState : PaperState} -> {0 undo : StateMap} -> {0 next : AtomIterator} ->
  registrationResult drawn applied = Right (Yielded afterState undo (Just next)) -> Void
registrationTerminal _ Nothing Refl impossible
registrationTerminal _ (Just (_, _)) Refl impossible

0 reachHere : {0 root, reached : AtomIterator} -> IteratorReach root reached -> root = reached
reachHere StartIterator = Refl
reachHere (FollowIterator {current = RegistersPlugin parent} _ drawn before counter) =
  void (registrationTerminal drawn (applyAction (OInsert drawn (ChildOf parent) plugin) before) counter)
reachHere (FollowIterator {current = Raises} _ _ _ counter) =
  case counter of Refl impossible
reachHere (FollowIterator {current = PureIteration} _ _ _ counter) =
  case counter of Refl impossible

public export
forwardMap : AtomIterator -> Nat -> StateMap
forwardMap member drawn probe = case iterateAt member drawn probe of
  Left _ => Nothing
  Right result => Just (forwardState result)

public export
0 forwardIsProjection : (member : AtomIterator) -> (drawn : Nat) -> (before : PaperState) ->
  (0 result : Iteration) -> iterateAt member drawn before = Right result ->
  forwardMap member drawn before = Just (forwardState result)
forwardIsProjection member drawn before _ ok = rewrite ok in Refl

||| The generated monoid (54), reading the successful branch. A draw's
||| forward is undefined at probes where its O-Insert would not fire.
||| An everywhere-raising iterator contributes no successful generators.
public export
data IteratorMonoid : AtomIterator -> StateMap -> Type where
  MonoidUnit : {0 iterator : AtomIterator} -> IteratorMonoid iterator partialIdentity
  MonoidCompose : {0 iterator : AtomIterator} -> {0 f, g : StateMap} ->
    IteratorMonoid iterator f -> IteratorMonoid iterator g ->
    IteratorMonoid iterator (partialCompose f g)
  MonoidForward : {0 iterator, member : AtomIterator} -> {0 result : Iteration} ->
    IteratorReach iterator member -> (drawn : Nat) ->
    (before : PaperState) ->
    iterateAt member drawn before = Right result ->
    IteratorMonoid iterator (forwardMap member drawn)
  MonoidInverse : {0 iterator, member : AtomIterator} -> {0 result : Iteration} ->
    IteratorReach iterator member -> (drawn : Nat) ->
    (before : PaperState) ->
    iterateAt member drawn before = Right result ->
    IteratorMonoid iterator (yieldedInverse result)

data TrivialMaps : AtomIterator -> Type where
  RaisingMaps : TrivialMaps Raises
  PureMaps : TrivialMaps PureIteration

0 trivialMapIdentity : {0 i : AtomIterator} -> {0 f : StateMap} -> TrivialMaps i ->
  IteratorMonoid i f -> (s : PaperState) -> f s = Just s
trivialMapIdentity _ MonoidUnit s = Refl
trivialMapIdentity {f = partialCompose f g} trivial (MonoidCompose first later) s =
  rewrite trivialMapIdentity trivial later s in trivialMapIdentity trivial first s
trivialMapIdentity RaisingMaps (MonoidForward reached _ _ witness) s =
  case reachHere reached of Refl => case witness of Refl impossible
trivialMapIdentity RaisingMaps (MonoidInverse reached _ _ witness) s =
  case reachHere reached of Refl => case witness of Refl impossible
trivialMapIdentity PureMaps (MonoidForward reached _ _ witness) s =
  case reachHere reached of Refl => Refl
trivialMapIdentity PureMaps (MonoidInverse reached _ _ witness) s =
  case reachHere reached of Refl => case witness of Refl => Refl

||| Def. 60 compares inverse maps extensionally and continuations by Def. 51.
||| Equality here is stronger, comparing maps at the same name draw. Failure
||| is observable separately from any successful registration yield.
public export
iterationYield : AtomIterator -> Nat -> PaperState ->
  Either Unit (Maybe Catalog, StateMap, Maybe AtomIterator)
iterationYield i drawn before = case iterateAt i drawn before of
  Left err => Left err
  Right (Yielded _ undo next) => Right (registeredComponent i, undo, next)
  where
    registeredComponent : AtomIterator -> Maybe Catalog
    registeredComponent (RegistersPlugin _) = Just Plugin
    registeredComponent Raises = Nothing
    registeredComponent PureIteration = Nothing

public export
StableUnder : AtomIterator -> Nat -> PaperState -> Maybe PaperState -> Type
StableUnder _ _ _ Nothing = Unit
StableUnder member drawn state (Just moved) =
  iterationYield member drawn moved = iterationYield member drawn state

public export
record IteratorIndependent (left, right : AtomIterator) where
  constructor MkIteratorIndependent
  0 commuteMaps : {0 f, g : StateMap} -> IteratorMonoid left f ->
    IteratorMonoid right g -> (state : PaperState) -> partialCompose f g state = partialCompose g f state
  0 stableLeftYield : (member : AtomIterator) -> (0 g : StateMap) ->
    IteratorReach left member -> IteratorMonoid right g ->
    (drawn : Nat) -> (state : PaperState) -> StableUnder member drawn state (g state)
  0 stableRightYield : (member : AtomIterator) -> (0 f : StateMap) ->
    IteratorReach right member -> IteratorMonoid left f ->
    (drawn : Nat) -> (state : PaperState) -> StableUnder member drawn state (f state)

0 preIdentity : (0 f, g : StateMap) -> (s : PaperState) ->
  g s = Just s -> partialCompose f g s = f s
preIdentity f g s same = rewrite same in Refl

0 postIdentity : (0 f, g : StateMap) -> (s : PaperState) ->
  ((t : PaperState) -> g t = Just t) -> partialCompose g f s = f s
postIdentity f g s identity with (f s)
  _ | Nothing = Refl
  _ | (Just out) = identity out

0 identityCommutes : {0 i, j : AtomIterator} -> {0 f, g : StateMap} ->
  TrivialMaps j -> IteratorMonoid i f -> IteratorMonoid j g ->
  (s : PaperState) -> partialCompose f g s = partialCompose g f s
identityCommutes {f} {g} trivial _ gIn s = trans
  (preIdentity f g s (trivialMapIdentity trivial gIn s))
  (sym (postIdentity f g s (trivialMapIdentity trivial gIn)))

0 stableIdentity : (member : AtomIterator) -> (drawn : Nat) -> (s : PaperState) ->
  (0 moved : Maybe PaperState) -> moved = Just s -> StableUnder member drawn s moved
stableIdentity _ _ _ _ Refl = Refl

0 stableTrivial : (member : AtomIterator) -> (drawn : Nat) -> (s : PaperState) ->
  {0 i : AtomIterator} -> {0 f : StateMap} -> TrivialMaps i -> IteratorMonoid i f ->
  StableUnder member drawn s (f s)
stableTrivial member drawn s trivial word =
  stableIdentity member drawn s _ (trivialMapIdentity trivial word s)

0 stableWithAny : (0 member : AtomIterator) -> TrivialMaps member ->
  (drawn : Nat) -> (s : PaperState) -> (0 moved : Maybe PaperState) ->
  StableUnder member drawn s moved
stableWithAny _ _ _ _ Nothing = ()
stableWithAny Raises RaisingMaps _ _ (Just _) = Refl
stableWithAny PureIteration PureMaps _ _ (Just _) = Refl

0 againstTrivial : {0 i, j : AtomIterator} -> TrivialMaps j -> IteratorIndependent i j
againstTrivial trivial = MkIteratorIndependent
  (identityCommutes trivial)
  (\member, _, _, word, drawn, s => stableTrivial member drawn s trivial word)
  (\member, f, reach, _, drawn, s =>
    case reachHere reach of Refl => stableWithAny member trivial drawn s (f s))

0 flipIndependent : {0 i, j : AtomIterator} -> IteratorIndependent i j -> IteratorIndependent j i
flipIndependent (MkIteratorIndependent commutes leftYields rightYields) =
  MkIteratorIndependent (\g, f, s => sym (commutes f g s)) rightYields leftYields

public export
data Command
  = InsertAt Nat (Parent Nat) Catalog
  | RetireAt Nat
  | RemoveAt Nat

public export
commandActor : Command -> Nat
commandActor (InsertAt n _ _) = n
commandActor (RetireAt n) = n
commandActor (RemoveAt n) = n

public export
commandAction : Command -> PaperAction
commandAction (InsertAt n parent c) = OInsert n parent (componentOf c)
commandAction (RetireAt n) = ORetire n
commandAction (RemoveAt n) = ORemove n

public export
commandTag : Command -> RuleTag
commandTag (InsertAt _ _ _) = OInsertTag
commandTag (RetireAt _) = ORetireTag
commandTag (RemoveAt _) = ORemoveTag

public export
data PaperEvent
  = Input Command
  | BeginAt Nat
  | FinishWithRegistration Nat Nat
  | FinishMarker Nat
  | AbortAt Nat
  | DivertWithRegistration Nat Nat
  | RaiseAt Nat
  | LeaveAt Nat
  | UnloadAt Nat (Maybe Nat)

public export
Fires : PaperAction -> RuleTag -> PaperState -> PaperState -> Type
Fires action tag before afterState =
  checkedApplyAction action before = Just (tag, afterState)

public export
programAt : Nat -> Catalog -> PaperState -> Type
programAt n c s = map fiberComponent (lookupFiber n (registry s)) = Just (componentOf c)

||| Paper-level atomic boundaries. This catalog has no L-Iter: each
||| program is a single application. Registrar’s finish must execute the
||| registration; L-Raise belongs to the failing iterator. An aborted divert
||| takes no iteration. The optional landing divert is included as well.
||| The host's split registration and its finish are one paper event.
public export
data PaperEdge : PaperEvent -> PaperState -> PaperState -> Type where
  CommandEdge : {0 c : Command} -> {0 before, afterState : PaperState} ->
    Fires (commandAction c) (commandTag c) before afterState ->
    PaperEdge (Input c) before afterState
  BeginEdge : {0 n : Nat} -> {0 before, afterState : PaperState} ->
    Fires (LBegin n) LBeginTag before afterState -> PaperEdge (BeginAt n) before afterState
  FinishEdge : {0 n, child : Nat} -> {0 before, middle, afterState : PaperState} ->
    programAt n Registrar before ->
    Fires (OInsert child (ChildOf n) plugin) OInsertTag before middle ->
    Fires (LAdvance n) LFinishTag middle afterState ->
    PaperEdge (FinishWithRegistration n child) before afterState
  FinishMarkerEdge : {0 n : Nat} -> {0 before, afterState : PaperState} ->
    programAt n Marker before -> Fires (LAdvance n) LFinishTag before afterState ->
    PaperEdge (FinishMarker n) before afterState
  AbortEdge : {0 n : Nat} -> {0 before, afterState : PaperState} ->
    Fires (LDivert n) LDivertTag before afterState -> PaperEdge (AbortAt n) before afterState
  DivertEdge : {0 n, child : Nat} -> {0 before, middle, afterState : PaperState} ->
    programAt n Registrar before ->
    Fires (OInsert child (ChildOf n) plugin) OInsertTag before middle ->
    Fires (LAdvance n) LDivertTag middle afterState ->
    PaperEdge (DivertWithRegistration n child) before afterState
  RaiseEdge : {0 n : Nat} -> {0 before, afterState : PaperState} ->
    programAt n Plugin before ->
    Fires (LAdvance n) LRaiseTag before afterState -> PaperEdge (RaiseAt n) before afterState
  LeaveEdge : {0 n : Nat} -> {0 before, afterState : PaperState} ->
    Fires (LLeave n) LLeaveTag before afterState -> PaperEdge (LeaveAt n) before afterState
  PlainUnloadEdge : {0 n : Nat} -> {0 before, afterState : PaperState} ->
    Fires (LUnload n) LUnloadTag before afterState -> PaperEdge (UnloadAt n Nothing) before afterState
  RetiringUnloadEdge : {0 n, child : Nat} -> {0 before, middle, afterState : PaperState} ->
    Fires (ORetire child) ORetireTag before middle ->
    Fires (LUnload n) LUnloadTag middle afterState -> PaperEdge (UnloadAt n (Just child)) before afterState

||| `PaperRun` checks every atomic boundary. The split host accumulator
||| does not track the generated retirement; any legal paper replay embeds
||| here by choosing its actual accumulator-generated retire at Unload.
||| This permissiveness at unload cannot strengthen a nonexistence proof.
public export
data PaperRun : List PaperEvent -> PaperState -> PaperState -> Type where
  PaperStop : {0 state : PaperState} -> PaperRun [] state state
  PaperNext : {0 event : PaperEvent} -> {0 rest : List PaperEvent} ->
    {0 before, middle, afterState : PaperState} ->
    PaperEdge event before middle -> PaperRun rest middle afterState ->
    PaperRun (event :: rest) before afterState

public export
openEvents : List PaperEvent
openEvents = [Input (InsertAt 0 Root Registrar), BeginAt 0,
  FinishWithRegistration 0 1, Input (RetireAt 1), Input (RemoveAt 1),
  Input (InsertAt 2 Root Plugin), Input (RetireAt 2)]

public export
0 checkedOpenEvents : PaperRun openEvents paperEmpty (DPair.fst paperOpenRun)
checkedOpenEvents = PaperNext (CommandEdge Refl) (PaperNext (BeginEdge Refl)
  (PaperNext (FinishEdge Refl Refl Refl) (PaperNext (CommandEdge Refl)
  (PaperNext (CommandEdge Refl) (PaperNext (CommandEdge Refl)
  (PaperNext (CommandEdge Refl) PaperStop))))))

public export
orchestration : List PaperEvent -> List Command
orchestration [] = []
orchestration (Input cmd :: rest) = cmd :: orchestration rest
orchestration (_ :: rest) = orchestration rest

public export
externalBirths : List Command -> List Nat
externalBirths [] = []
externalBirths (InsertAt n _ _ :: rest) = n :: externalBirths rest
externalBirths (_ :: rest) = externalBirths rest

public export
registering : PaperEvent -> Maybe (Nat, Nat)
registering (FinishWithRegistration n child) = Just (n, child)
registering (DivertWithRegistration n child) = Just (n, child)
registering _ = Nothing

public export
registeredNames : List PaperEvent -> List Nat
registeredNames [] = []
registeredNames (event :: rest) = case registering event of
  Nothing => registeredNames rest
  Just (_, child) => child :: registeredNames rest

public export
paperBirths : List PaperEvent -> List (Nat, Catalog)
paperBirths [] = []
paperBirths (Input (InsertAt n _ c) :: rest) = (n, c) :: paperBirths rest
paperBirths (event :: rest) = case registering event of
  Nothing => paperBirths rest
  Just (_, child) => (child, Plugin) :: paperBirths rest

public export
openCommands : List Command
openCommands = [InsertAt 0 Root Registrar, RetireAt 1, RemoveAt 1,
                InsertAt 2 Root Plugin, RetireAt 2]

public export
0 checkedOpenOrchestration : orchestration openEvents = openCommands
checkedOpenOrchestration = Refl

public export
0 openBirthsUnique : UniqueKeys (map fst (paperBirths openEvents))
openBirthsUnique = case paperOpenHealth of (_, _, _, _, _, unique) => unique

public export
PairwiseIndependent : List (Nat, Catalog) -> Type
PairwiseIndependent roster = (n, m : Nat) -> (c, d : Catalog) ->
  Elem (n, c) roster -> Elem (m, d) roster -> Not (n = m) ->
  IteratorIndependent (iteratorFor n c) (iteratorFor m d)

FirstRegistrar : List (Nat, Catalog) -> Type
FirstRegistrar [] = Unit
FirstRegistrar ((n, Registrar) :: rest) = (n = 0, FirstRegistrar rest)
FirstRegistrar ((n, Plugin) :: rest) = FirstRegistrar rest
FirstRegistrar ((n, Marker) :: rest) = FirstRegistrar rest

0 onlyOneRegistrar : (roster : List (Nat, Catalog)) -> FirstRegistrar roster ->
  (n : Nat) -> Elem (n, Registrar) roster -> n = 0
onlyOneRegistrar [] _ _ absent = void (uninhabited absent)
onlyOneRegistrar ((_, Registrar) :: rest) (first, _) _ Here = first
onlyOneRegistrar ((_, Registrar) :: rest) (_, tail) n (There later) =
  onlyOneRegistrar rest tail n later
onlyOneRegistrar ((_, Plugin) :: rest) tail n (There later) =
  onlyOneRegistrar rest tail n later
onlyOneRegistrar ((_, Marker) :: rest) tail n (There later) =
  onlyOneRegistrar rest tail n later

||| (55) for distinct *names*, including self-commutation of a component
||| instantiated at more than one name. There is only one registering actor.
0 oneRegistrarIndependent : (roster : List (Nat, Catalog)) ->
  FirstRegistrar roster -> PairwiseIndependent roster
oneRegistrarIndependent roster sole n m Registrar Registrar left right distinct =
  void (distinct (trans (onlyOneRegistrar roster sole n left) (sym (onlyOneRegistrar roster sole m right))))
oneRegistrarIndependent _ _ _ _ Registrar Plugin _ _ _ = againstTrivial RaisingMaps
oneRegistrarIndependent _ _ _ _ Registrar Marker _ _ _ = againstTrivial PureMaps
oneRegistrarIndependent _ _ _ _ Plugin Registrar _ _ _ = flipIndependent (againstTrivial RaisingMaps)
oneRegistrarIndependent _ _ _ _ Marker Registrar _ _ _ = flipIndependent (againstTrivial PureMaps)
oneRegistrarIndependent _ _ _ _ Plugin Plugin _ _ _ = againstTrivial RaisingMaps
oneRegistrarIndependent _ _ _ _ Plugin Marker _ _ _ = againstTrivial PureMaps
oneRegistrarIndependent _ _ _ _ Marker Plugin _ _ _ = againstTrivial RaisingMaps
oneRegistrarIndependent _ _ _ _ Marker Marker _ _ _ = againstTrivial PureMaps

||| Both clauses of (55) at every probe, with the guarded Def. 47 maps.
||| No distinct pair in this birth roster has two registering iterators.
public export
0 openDef60 : PairwiseIndependent (paperBirths openEvents)
openDef60 = oneRegistrarIndependent (paperBirths openEvents) (Refl, ())

public export
0 paperCuts : {0 tape : List PaperEvent} -> {0 first, last : PaperState} ->
  PaperRun tape first last -> List PaperState
paperCuts {first} PaperStop = [first]
paperCuts {first} (PaperNext _ suffix) = first :: paperCuts suffix

public export
noRaise : PaperEvent -> Bool
noRaise (RaiseAt _) = False
noRaise _ = True

public export
0 OpenCutsHealthy : Type
OpenCutsHealthy =
  ( all (wellFormed {name = Nat} {key = Bool}) (paperCuts checkedOpenEvents) = True
  , all noFailedFibers (paperCuts checkedOpenEvents) = True
  , all noRaise openEvents = True
  , quiet (DPair.fst paperOpenRun) = True )

public export
0 openAllCuts : OpenCutsHealthy
openAllCuts = (Refl, Refl, Refl, Refl)

||| From an empty registry, the starts of the maximal installed
||| intervals of Def. 53 are exactly L-Begin events (Table 1).
public export
openingActor : PaperEvent -> Maybe Nat
openingActor (BeginAt n) = Just n
openingActor _ = Nothing

public export
episodeCount : List PaperEvent -> Nat -> Nat
episodeCount tape n = length (filter (listMember n . (\m => [m])) (mapMaybe openingActor tape))

public export
closesAfter : Nat -> List PaperState -> Bool
closesAfter n [] = False
closesAfter n [s] = False
closesAfter n (before :: afterState :: rest) =
  (installedAt n before && not (installedAt n afterState)) ||
  closesAfter n (afterState :: rest)

||| Lemma 72 and the first phase of Thm. 73: the only eligible withdrawals
||| are registrations made in closing episodes. A successful O-Remove is
||| not itself a withdrawal of a birth by the proof's reduction.
public export
0 withdrawnNames : {0 tape : List PaperEvent} -> {0 first, last : PaperState} ->
  PaperRun tape first last -> List Nat
withdrawnNames PaperStop = []
withdrawnNames (PaperNext {event} step suffix) =
  case registering event of
    Nothing => withdrawnNames suffix
    Just (owner, child) => if closesAfter owner (paperCuts suffix)
      then child :: withdrawnNames suffix else withdrawnNames suffix

public export
0 openWithdrawsNothing : withdrawnNames checkedOpenEvents = []
openWithdrawsNothing = Refl

public export
openEnd : PaperState
openEnd = DPair.fst paperOpenRun

public export
0 openSupportRoster : (n : Nat) ->
  (isSupported n openEnd = True -> Elem n [0], Elem n [0] -> isSupported n openEnd = True)
openSupportRoster Z = (\_ => Here, \_ => Refl)
openSupportRoster (S Z) = (\bad => case bad of Refl impossible, \e => case e of There later => void (uninhabited later))
openSupportRoster (S (S Z)) = (\bad => case bad of Refl impossible, \e => case e of There later => void (uninhabited later))
openSupportRoster (S (S (S n))) = (\bad => case bad of Refl impossible, \e => case e of There later => void (uninhabited later))

public export
record SupportEnumeration (state : PaperState) (order : List Nat) where
  constructor MkSupportEnumeration
  0 oneOfEach : UniqueKeys order
  0 allSupported : (n : Nat) -> Elem n order -> isSupported n state = True
  0 includesSupported : (n : Nat) -> isSupported n state = True -> Elem n order
  0 linSupport : (m, n : Nat) -> Elem m order -> Elem n order ->
    SupportPath (the (DecEq Nat) %search) state m n -> BeforeIn m n order

public export
isCommand : PaperEvent -> Bool
isCommand (Input _) = True
isCommand _ = False

public export
data CommandsOnly : List PaperEvent -> Type where
  EmptyCommands : CommandsOnly []
  MoreCommands : {0 event : PaperEvent} -> {0 rest : List PaperEvent} ->
    isCommand event = True -> CommandsOnly rest -> CommandsOnly (event :: rest)

||| Thm. 73(1) priority is strict: every earlier event of an orchestrator-
||| inserted fiber's command is itself orchestration. The split locates
||| the exact command occurrence (not just some command with that label).
public export
RootsFirst : List PaperEvent -> Type
RootsFirst tape = (front, suffix : List PaperEvent) -> (cmd : Command) ->
  tape = front ++ Input cmd :: suffix ->
  Elem (commandActor cmd) (externalBirths (orchestration tape)) ->
  CommandsOnly front

||| Other commands follow the exact event of the registration that gave
||| them an actor (raw names are unique in the sequences under discussion).
public export
AfterRegistration : List PaperEvent -> Type
AfterRegistration tape = (front, suffix : List PaperEvent) -> (cmd : Command) ->
  tape = front ++ Input cmd :: suffix ->
  Not (Elem (commandActor cmd) (externalBirths (orchestration tape))) ->
  Elem (commandActor cmd) (registeredNames front)

0 noRegistrationsInCommands : {0 tape : List PaperEvent} -> CommandsOnly tape ->
  registeredNames tape = []
noRegistrationsInCommands EmptyCommands = Refl
noRegistrationsInCommands (MoreCommands {event = Input _} _ rest) = noRegistrationsInCommands rest
noRegistrationsInCommands (MoreCommands {event = BeginAt _} Refl _) impossible
noRegistrationsInCommands (MoreCommands {event = FinishWithRegistration _ _} Refl _) impossible
noRegistrationsInCommands (MoreCommands {event = FinishMarker _} Refl _) impossible
noRegistrationsInCommands (MoreCommands {event = AbortAt _} Refl _) impossible
noRegistrationsInCommands (MoreCommands {event = DivertWithRegistration _ _} Refl _) impossible
noRegistrationsInCommands (MoreCommands {event = RaiseAt _} Refl _) impossible
noRegistrationsInCommands (MoreCommands {event = LeaveAt _} Refl _) impossible
noRegistrationsInCommands (MoreCommands {event = UnloadAt _ _} Refl _) impossible

0 takeCommands : (front : List PaperEvent) -> {0 suffix : List PaperEvent} ->
  CommandsOnly (front ++ suffix) -> CommandsOnly front
takeCommands [] _ = EmptyCommands
takeCommands (_ :: rest) (MoreCommands command earlier) = MoreCommands command (takeCommands rest earlier)

-- Find the actual cut for an arbitrary command occurrence in the projection.
-- Nothing in this operation requires a fixed candidate scheduling word.
data CommandCut : Command -> List Command -> List Command -> List PaperEvent -> Type where
  FoundCommand : {0 cmd : Command} -> {0 earlier, later : List Command} ->
    (front, suffix : List PaperEvent) ->
    orchestration front = earlier -> orchestration suffix = later ->
    CommandCut cmd earlier later (front ++ Input cmd :: suffix)

0 liftPastLife : {0 cmd : Command} -> {0 earlier, later : List Command} ->
  {0 tape : List PaperEvent} -> (event : PaperEvent) ->
  ((front : List PaperEvent) -> orchestration (event :: front) = orchestration front) ->
  CommandCut cmd earlier later tape -> CommandCut cmd earlier later (event :: tape)
liftPastLife event silent (FoundCommand pre post left right) =
  FoundCommand (event :: pre) post (trans (silent pre) left) right

0 listConsInj : {0 a : Type} -> {0 h, k : a} -> {0 xs, ys : List a} ->
  h :: xs = k :: ys -> (h = k, xs = ys)
listConsInj Refl = (Refl, Refl)

0 cutAtCommand : (tape : List PaperEvent) -> (earlier : List Command) ->
  (cmd : Command) -> (later : List Command) ->
  orchestration tape = earlier ++ cmd :: later -> CommandCut cmd earlier later tape
cutAtCommand [] earlier cmd later exact = void (notEmpty earlier exact)
  where
    0 notEmpty : (pre : List Command) -> [] = pre ++ cmd :: later -> Void
    notEmpty [] Refl impossible
    notEmpty (_ :: _) Refl impossible
cutAtCommand (Input found :: rest) [] cmd later exact =
  case listConsInj exact of
    (Refl, tailEq) => FoundCommand [] rest Refl tailEq
cutAtCommand (Input found :: rest) (first :: earlier) cmd later exact =
  case listConsInj exact of
    (headEq, tailEq) => case cutAtCommand rest earlier cmd later tailEq of
      FoundCommand front suffix left right =>
        FoundCommand (Input found :: front) suffix (trans (cong (found ::) left)
          (cong (\h => h :: earlier) headEq)) right
cutAtCommand (BeginAt n :: rest) earlier cmd later exact =
  liftPastLife (BeginAt n) (\_ => Refl) (cutAtCommand rest earlier cmd later exact)
cutAtCommand (FinishWithRegistration n child :: rest) earlier cmd later exact =
  liftPastLife (FinishWithRegistration n child) (\_ => Refl) (cutAtCommand rest earlier cmd later exact)
cutAtCommand (FinishMarker n :: rest) earlier cmd later exact =
  liftPastLife (FinishMarker n) (\_ => Refl) (cutAtCommand rest earlier cmd later exact)
cutAtCommand (AbortAt n :: rest) earlier cmd later exact =
  liftPastLife (AbortAt n) (\_ => Refl) (cutAtCommand rest earlier cmd later exact)
cutAtCommand (DivertWithRegistration n child :: rest) earlier cmd later exact =
  liftPastLife (DivertWithRegistration n child) (\_ => Refl) (cutAtCommand rest earlier cmd later exact)
cutAtCommand (RaiseAt n :: rest) earlier cmd later exact =
  liftPastLife (RaiseAt n) (\_ => Refl) (cutAtCommand rest earlier cmd later exact)
cutAtCommand (LeaveAt n :: rest) earlier cmd later exact =
  liftPastLife (LeaveAt n) (\_ => Refl) (cutAtCommand rest earlier cmd later exact)
cutAtCommand (UnloadAt n child :: rest) earlier cmd later exact =
  liftPastLife (UnloadAt n child) (\_ => Refl) (cutAtCommand rest earlier cmd later exact)

||| A stronger obstruction than endpoint mismatch: even an arbitrary event
||| word cannot have this orchestration projection and both placements.
||| Registration(C) < Remove(C) < Insert(P) < Registration(C).
0 notAnExternalName : (n : Nat) -> Not (n = 0) -> Not (n = 2) ->
  Elem n [0, 2] -> Void
notAnExternalName n notZero notTwo member = reject [0, 2] (notZero, notTwo, ()) member
  where
    Avoids : List Nat -> Type
    Avoids [] = Unit
    Avoids (x :: xs) = (Not (n = x), Avoids xs)

    0 reject : (xs : List Nat) -> Avoids xs -> Elem n xs -> Void
    reject [] _ absent = uninhabited absent
    reject (_ :: _) (wrong, _) Here = wrong Refl
    reject (_ :: rest) (_, wrong) (There later) = reject rest wrong later

public export
commandsForChild : Nat -> List Command
commandsForChild child = [InsertAt 0 Root Registrar, RetireAt child, RemoveAt child,
                          InsertAt 2 Root Plugin, RetireAt 2]

public export
0 openPlacementImpossible : (child : Nat) -> Not (child = 0) -> Not (child = 2) ->
  (tape : List PaperEvent) -> orchestration tape = commandsForChild child ->
  RootsFirst tape -> AfterRegistration tape -> Void
openPlacementImpossible child notZero notTwo tape same roots other =
  case cutAtCommand tape [InsertAt 0 Root Registrar, RetireAt child, RemoveAt child]
         (InsertAt 2 Root Plugin) [RetireAt 2] same of
    FoundCommand beforeP afterP prior _ =>
      cutBeforeRoot beforeP afterP Refl prior
        (roots beforeP afterP (InsertAt 2 Root Plugin) Refl
          (rewrite same in There Here))
  where
    0 cutBeforeRoot : (beforeP, afterP : List PaperEvent) ->
      tape = beforeP ++ Input (InsertAt 2 Root Plugin) :: afterP ->
      orchestration beforeP = [InsertAt 0 Root Registrar, RetireAt child, RemoveAt child] ->
      CommandsOnly beforeP -> Void
    cutBeforeRoot beforeP afterP shape prior noLife =
      case cutAtCommand beforeP [InsertAt 0 Root Registrar, RetireAt child]
             (RemoveAt child) [] prior of
        FoundCommand beforeC afterC _ _ => uninhabited
          (replace {p = Elem child} (noRegistrationsInCommands (takeCommands beforeC noLife))
            (other beforeC (afterC ++ Input (InsertAt 2 Root Plugin) :: afterP)
              (RemoveAt child)
              (trans shape (sym (appendAssociative beforeC (Input (RemoveAt child) :: afterC)
                (Input (InsertAt 2 Root Plugin) :: afterP))))
              (rewrite same in notAnExternalName child notZero notTwo)))

public export
lifecycleActor : PaperEvent -> Maybe Nat
lifecycleActor (Input _) = Nothing
lifecycleActor (BeginAt n) = Just n
lifecycleActor (FinishWithRegistration n _) = Just n
lifecycleActor (FinishMarker n) = Just n
lifecycleActor (AbortAt n) = Just n
lifecycleActor (DivertWithRegistration n _) = Just n
lifecycleActor (RaiseAt n) = Just n
lifecycleActor (LeaveAt n) = Just n
lifecycleActor (UnloadAt n _) = Just n

public export
compressActors : Maybe Nat -> List Nat -> List Nat
compressActors _ [] = []
compressActors Nothing (n :: rest) = n :: compressActors (Just n) rest
compressActors (Just prior) (n :: rest) = case decEq prior n of
  Yes _ => compressActors (Just n) rest
  No _ => n :: compressActors (Just n) rest

||| Maximal installed intervals (Def. 53), not a count of L-Finish rules.
||| The lifecycle actor blocks ignore interspersed orchestration steps.
public export
record OrderedEpisodes (0 tape : List PaperEvent) (0 order : List Nat) where
  constructor MkOrderedEpisodes
  0 oneEpisodePerName : (n : Nat) -> episodeCount tape n =
    if listMember n order then 1 else 0
  0 opensInOrder : mapMaybe openingActor tape = order
  0 episodeBlocks : compressActors Nothing (mapMaybe lifecycleActor tape) = order

-- The generated part of the accumulator for this one-iteration catalog.
-- An O-Remove of the child does not clear a parent's accumulator. It is
-- retained until the parent unloads, independently of its host-local map.
0 nextInverse : Nat -> Maybe Nat -> PaperEvent -> Maybe Nat
nextInverse actor old (BeginAt n) = case decEq actor n of
  Yes _ => Nothing
  No _ => old
nextInverse actor old (UnloadAt n _) = case decEq actor n of
  Yes _ => Nothing
  No _ => old
nextInverse actor old event = case registering event of
  Nothing => old
  Just (owner, child) => case decEq actor owner of
    Yes _ => Just child
    No _ => old

public export
0 generatedInverseAt : List PaperEvent -> Nat -> Maybe Nat
generatedInverseAt tape n = foldl (nextInverse n) Nothing tape

||| Paper accumulator provenance, in addition to the checked local LTS:
||| a registering iterator yields retirement of exactly its own draw.
public export
0 InversesFromOwnRegistration : List PaperEvent -> Type
InversesFromOwnRegistration tape = (front, afterState : List PaperEvent) ->
  (actor : Nat) -> (child : Maybe Nat) -> tape = front ++ UnloadAt actor child :: afterState ->
  generatedInverseAt front actor = child

public export
renameCommand : NameBijection Nat -> Command -> Command
renameCommand rho (InsertAt n Root c) = InsertAt (renameForward rho n) Root c
renameCommand rho (InsertAt n (ChildOf p) c) =
  InsertAt (renameForward rho n) (ChildOf (renameForward rho p)) c
renameCommand rho (RetireAt n) = RetireAt (renameForward rho n)
renameCommand rho (RemoveAt n) = RemoveAt (renameForward rho n)

||| Def. 53 and Lemmas 56/72: ambient and tables agree everywhere; the
||| registry/control comparison omits just names licensed by the deletion.
||| The host relation supplies domain, component, lifecycle, parent, view,
||| retired bit and local accumulator. The last field adds Def. 47's
||| generated inverse, which the split host does not store in its closure.
public export
record EndpointAfterWithdrawal
  (0 dropped : List Nat) (rho : NameBijection Nat)
  (0 source, target : PaperState) (0 sourceTape, targetTape : List PaperEvent) where
  constructor MkEndpointAfterWithdrawal
  0 ambientUnchanged : worldState source = worldState target
  0 tablesUnchanged : (n : Nat) -> (k : Bool) ->
    lookupBinding {value = const Unit} k (effectTables (projectEffectState source) n) =
    lookupBinding {value = const Unit} k
      (effectTables (projectEffectState target) (renameForward rho n))
  0 controlsOutsideWithdrawal : (n : Nat) -> Not (Elem n dropped) ->
    MaybeFiberRelatedBy rho
      (lookupFiber {key = Bool} {value = const Unit} {world = Unit} {error = Unit} n (registry source))
      (lookupFiber {key = Bool} {value = const Unit} {world = Unit} {error = Unit}
        (renameForward rho n) (registry target))
  0 inverseOutsideWithdrawal : (n : Nat) -> Not (Elem n dropped) ->
    map (renameForward rho) (generatedInverseAt sourceTape n) =
    generatedInverseAt targetTape (renameForward rho n)

0 openCounts : (n : Nat) -> episodeCount openEvents n =
  if listMember n [0] then 1 else 0
openCounts Z = Refl
openCounts (S n) = Refl

public export
0 checkedOpenEpisodes : OrderedEpisodes openEvents [0]
checkedOpenEpisodes = MkOrderedEpisodes {tape = openEvents} {order = [0]} openCounts Refl Refl

public export
isUnload : PaperEvent -> Bool
isUnload (UnloadAt _ _) = True
isUnload _ = False

public export
hasUnload : List PaperEvent -> Bool
hasUnload [] = False
hasUnload (event :: rest) = isUnload event || hasUnload rest

public export
0 openNoClosingEpisode : hasUnload openEvents = False
openNoClosingEpisode = Refl

||| Thm. 73(1), lines 2303–2305, specialized to the typed open trace.
||| The deletion phase has no licensed withdrawals here. Thus its
||| order-preserving projection is the *entire* original orchestration word.
||| The result even allows Lemma 56 name changes fixing externally given
||| names, which the literal canonical form does not need to use.
public export
record Paper73CanonicalResult where
  constructor MkPaper73CanonicalResult
  canonicalTape : List PaperEvent
  canonicalEnd : PaperState
  0 canonicalRun : PaperRun canonicalTape paperEmpty canonicalEnd
  0 canonicalAccumulator : InversesFromOwnRegistration canonicalTape
  names : NameBijection Nat
  0 rootsFixedByNames : (n : Nat) -> Elem n (externalBirths openCommands) ->
    renameForward names n = n
  0 sameOrderedOrchestration : orchestration canonicalTape = map (renameCommand names) openCommands
  0 rootsBeforeLife : RootsFirst canonicalTape
  0 otherAfterBirth : AfterRegistration canonicalTape
  0 reachesUpToWithdrawn : EndpointAfterWithdrawal (withdrawnNames checkedOpenEvents)
    names openEnd canonicalEnd openEvents canonicalTape
  order : List Nat
  0 orderLinearizesSupport : SupportEnumeration openEnd order
  0 onlyOrderedEpisodes : OrderedEpisodes canonicalTape
    (map (renameForward names) order)

0 noOneZero : (the Nat 1) = 0 -> Void
noOneZero Refl impossible

0 noOneTwo : (the Nat 1) = 2 -> Void
noOneTwo Refl impossible

0 renameDistinctFromFixed : (rho : NameBijection Nat) -> (child, fixed : Nat) ->
  renameForward rho fixed = fixed -> Not (child = fixed) ->
  Not (renameForward rho child = fixed)
renameDistinctFromFixed rho child fixed fixedName distinct collision = distinct
  (trans (sym (renameLeftInverse rho child))
    (trans (cong (renameBackward rho) (trans collision (sym fixedName))) (renameLeftInverse rho fixed)))

0 renamedCommandsShape : (rho : NameBijection Nat) ->
  renameForward rho 0 = 0 -> renameForward rho 2 = 2 ->
  map (renameCommand rho) openCommands = commandsForChild (renameForward rho 1)
renamedCommandsShape rho root0 root2 = rewrite root0 in rewrite root2 in Refl

||| This rejects *every* typed candidate, at *every* endpoint and after
||| *every* permissible name bijection. The placement cycle already refutes
||| its necessary word-level obligations, independent of how it proposes to
||| realize episodes or represent the final state.
public export
0 paperThm73Part1Refuted : Paper73CanonicalResult -> Void
paperThm73Part1Refuted result = openPlacementImpossible (renameForward (names result) 1)
  (renameDistinctFromFixed (names result) 1 0 (rootsFixedByNames result 0 Here) noOneZero)
  (renameDistinctFromFixed (names result) 1 2 (rootsFixedByNames result 2 (There Here)) noOneTwo)
  (canonicalTape result)
  (trans (sameOrderedOrchestration result) (renamedCommandsShape (names result)
    (rootsFixedByNames result 0 Here) (rootsFixedByNames result 2 (There Here))))
  (rootsBeforeLife result) (otherAfterBirth result)

-- Lemma 71(2), lines 2235–2260. The literal O-Insert rule at 1281
-- allows a present non-root parent. Its parent-presence guard is omitted
-- by the sentence about premises "read at n" or relaxed by a smaller
-- registry. A smaller registry can LOSE the parent of the later insertion.
-- Repair this local premise by requiring the O-Insert parent at the earlier
-- cut, equivalently here forbidding the activation to generate that parent.
-- A restriction to external root insertions makes the premise automatic;
-- it does NOT fix the global root-hoisting phase of Theorem 73.
public export
registrationCut : PaperState
registrationCut = extendMap (LBegin 0) (extendMap (OInsert 0 Root registrar) paperEmpty)

public export
afterOpenRegistration : PaperState
afterOpenRegistration = extendMap (LAdvance 0)
  (extendMap (OInsert 1 (ChildOf 0) plugin) registrationCut)

public export
parentGuardCommand : Command
parentGuardCommand = InsertAt 2 (ChildOf 1) Marker

public export
parentGuardEnd : PaperState
parentGuardEnd = extendMap (commandAction parentGuardCommand) afterOpenRegistration

public export
parentGuardEvents : List PaperEvent
parentGuardEvents = [Input (InsertAt 0 Root Registrar), BeginAt 0,
  FinishWithRegistration 0 1, Input parentGuardCommand]

public export
0 checkedParentGuardEvents : PaperRun parentGuardEvents paperEmpty parentGuardEnd
checkedParentGuardEvents = PaperNext (CommandEdge Refl) (PaperNext (BeginEdge Refl)
  (PaperNext (FinishEdge Refl Refl Refl) (PaperNext (CommandEdge Refl) PaperStop)))

public export
0 adjacentFinishEdge : PaperEdge (FinishWithRegistration 0 1) registrationCut afterOpenRegistration
adjacentFinishEdge = FinishEdge {n = 0} {child = 1} {before = registrationCut}
  {middle = extendMap (OInsert 1 (ChildOf 0) plugin) registrationCut}
  {afterState = afterOpenRegistration} Refl Refl Refl

public export
0 adjacentInsertExists : (end : PaperState ** PaperEdge (Input parentGuardCommand) afterOpenRegistration end)
adjacentInsertExists = (_ ** CommandEdge {c = parentGuardCommand} {before = afterOpenRegistration} Refl)

public export
0 adjacentParentGuardHypotheses :
  ( PairwiseIndependent (paperBirths parentGuardEvents)
  , wellFormed registrationCut = True
  , Not ((the Nat 0) = commandActor parentGuardCommand)
  , Not (registering (FinishWithRegistration 0 1) = Just (0, commandActor parentGuardCommand)) )
adjacentParentGuardHypotheses =
  (oneRegistrarIndependent (paperBirths parentGuardEvents) (Refl, ()), Refl, noSameActor, noSameBirth)
  where
    0 noSameActor : (the Nat 0) = 2 -> Void
    noSameActor Refl impossible

    0 noSameBirth : Just (the Nat 0, the Nat 1) = Just (the Nat 0, the Nat 2) -> Void
    noSameBirth Refl impossible

public export
0 parentGuardChanges :
  ( parentPresent {key = Bool} {value = const Unit} {world = Unit} {error = Unit}
      (ChildOf (the Nat 1)) (registry registrationCut) = False
  , parentPresent {key = Bool} {value = const Unit} {world = Unit} {error = Unit}
      (ChildOf (the Nat 1)) (registry afterOpenRegistration) = True )
parentGuardChanges = (Refl, Refl)

0 cannotFire : {0 action : PaperAction} -> {0 before, afterState : PaperState} ->
  {0 tag : RuleTag} -> checkedApplyAction action before = Nothing ->
  Fires action tag before afterState -> Void
cannotFire no yes = case trans (sym no) yes of Refl impossible

||| Refutes the *forward applicability* conclusion of literal Lemma 71(2),
||| hence also any swapped replay up to any endpoint equivalence. The two
||| actual adjacent actors are 0 and 2, and the step of 0 registers 1, not 2.
||| Not a counterexample to the root-insert-only restriction: this command
||| expressly names a parent. The open trace above uses only root inserts.
public export
0 literalLemma71Part2Refuted : (cut : PaperState) ->
  PaperEdge (Input parentGuardCommand) registrationCut cut -> Void
literalLemma71Part2Refuted cut (CommandEdge fired) =
  cannotFire {action = commandAction parentGuardCommand} {before = registrationCut}
    {afterState = cut} {tag = OInsertTag} Refl fired

public export
activationActor : PaperEvent -> Maybe Nat
activationActor (BeginAt n) = Just n
activationActor (FinishWithRegistration n _) = Just n
activationActor (FinishMarker n) = Just n
activationActor _ = Nothing

public export
eligible71Second : PaperEvent -> PaperEvent -> Bool
eligible71Second left (Input cmd) = case activationActor left of
  Nothing => False
  Just n => case decEq n (commandActor cmd) of
    Yes _ => False
    No _ => case registering left of
      Nothing => True
      Just (_, child) => case decEq child (commandActor cmd) of
        Yes _ => False
        No _ => True
eligible71Second _ _ = False

public export
hasAdjacent71Second : List PaperEvent -> Bool
hasAdjacent71Second [] = False
hasAdjacent71Second [one] = False
hasAdjacent71Second (first :: second :: rest) =
  eligible71Second first second || hasAdjacent71Second (second :: rest)

||| In the Theorem 73 trace there is *no* available Lemma 71(2) redex.
||| Finish/Retire is adjacent, but Retire acts on the very birth of Finish.
||| The late root insertion is adjacent to a removal, not to an activation.
public export
0 openNotAdjacent71 : hasAdjacent71Second openEvents = False
openNotAdjacent71 = Refl

public export
0 parentGuardReallyAdjacent71 : hasAdjacent71Second parentGuardEvents = True
parentGuardReallyAdjacent71 = Refl

public export
childRetiredCut : PaperState
childRetiredCut = extendMap (ORetire 1) afterOpenRegistration

||| The local crossing needed by "Orchestration steps go next" is not
||| Lemma 71(2) here. Remove(1); Insert(2) are two orchestration steps;
||| swapping them both breaks original order and fails O-Insert's guard.
public export
0 lateRootCrossingRemovalBlocked : checkedApplyAction (OInsert 2 Root plugin) childRetiredCut = Nothing
lateRootCrossingRemovalBlocked = Refl

public export
0 lateCommandsAdjacentInOriginal : openEvents =
  [Input (InsertAt 0 Root Registrar), BeginAt 0, FinishWithRegistration 0 1, Input (RetireAt 1)] ++
  [Input (RemoveAt 1), Input (InsertAt 2 Root Plugin), Input (RetireAt 2)]
lateCommandsAdjacentInOriginal = Refl

0 keysFromLookup : (Component Bool (const Unit) Unit Unit -> CoeffectSpec Bool) ->
  Maybe (Fiber Nat Bool (const Unit) Unit Unit) -> List Bool
keysFromLookup spec Nothing = []
keysFromLookup spec (Just fiber) = dependencies (spec (fiberComponent fiber))

0 keysAt : (Component Bool (const Unit) Unit Unit -> CoeffectSpec Bool) ->
  Nat -> PaperState -> List Bool
keysAt spec n s = keysFromLookup spec (lookupFiber n (registry s))

0 providesOnlyFalse : (n : Nat) -> (k : Bool) ->
  Elem k (keysAt componentProvisions n openEnd) -> k = False
providesOnlyFalse Z _ absent = void (uninhabited absent)
providesOnlyFalse (S Z) _ absent = void (uninhabited absent)
providesOnlyFalse (S (S Z)) _ Here = Refl
providesOnlyFalse (S (S Z)) _ (There absent) = void (uninhabited absent)
providesOnlyFalse (S (S (S _))) _ absent = void (uninhabited absent)

0 declaresOnlyTrue : (n : Nat) -> (k : Bool) ->
  Elem k (keysAt componentDependencies n openEnd) -> k = True
declaresOnlyTrue Z _ absent = void (uninhabited absent)
declaresOnlyTrue (S Z) _ absent = void (uninhabited absent)
declaresOnlyTrue (S (S Z)) _ Here = Refl
declaresOnlyTrue (S (S Z)) _ (There absent) = void (uninhabited absent)
declaresOnlyTrue (S (S (S _))) _ absent = void (uninhabited absent)

0 keyAtFromFound : (spec : Component Bool (const Unit) Unit Unit -> CoeffectSpec Bool) ->
  (s : PaperState) -> (n : Nat) ->
  (fiber : Fiber Nat Bool (const Unit) Unit Unit) ->
  lookupFiber n (registry s) = Just fiber ->
  keysAt spec n s = dependencies (spec (fiberComponent fiber))
keyAtFromFound spec s n fiber found = cong (keysFromLookup spec) found

0 falseNotTrueHere : False = True -> Void
falseNotTrueHere Refl impossible

0 openNoPrecedence : (m, n : Nat) ->
  PrecedenceEdge (the (DecEq Nat) %search) m n openEnd -> Void
openNoPrecedence m n (MkPrecedenceEdge key provider consumer providerHere consumerHere provides declares) =
  falseNotTrueHere (trans
    (sym (providesOnlyFalse m key (replace {p = Elem key}
      (sym (keyAtFromFound componentProvisions openEnd m provider providerHere)) provides)))
    (declaresOnlyTrue n key (replace {p = Elem key}
      (sym (keyAtFromFound componentDependencies openEnd n consumer consumerHere)) declares)))

0 paperParentAt : Nat -> PaperState -> Maybe (Parent Nat)
paperParentAt n s = map fiberParent (lookupFiber {key = Bool} {value = const Unit}
  {world = Unit} {error = Unit} n (registry s))

0 parentAtOpenEnd : (n : Nat) ->
  Either (paperParentAt n openEnd = Nothing) (paperParentAt n openEnd = Just Root)
parentAtOpenEnd Z = Right Refl
parentAtOpenEnd (S Z) = Left Refl
parentAtOpenEnd (S (S Z)) = Right Refl
parentAtOpenEnd (S (S (S _))) = Left Refl

0 openNoSupportEdge : (m, n : Nat) ->
  SupportEdge (the (DecEq Nat) %search) openEnd m n -> Void
openNoSupportEdge m n (SupportPrecedence edge) = openNoPrecedence m n edge
openNoSupportEdge m n (SupportParent (MkParentSupportEdge fiber found childOf)) =
  case parentAtOpenEnd n of
    Left absent => notPresent (trans (sym absent) parent)
    Right root => notChild (trans (sym root) parent)
  where
    0 parent : paperParentAt n openEnd = Just (ChildOf m)
    parent = trans (cong (map fiberParent) found) (cong Just childOf)

    0 notPresent : Nothing = Just (ChildOf m) -> Void
    notPresent Refl impossible

    0 notChild : Just Root = Just (ChildOf m) -> Void
    notChild Refl impossible

public export
0 openPrecedenceAcyclic : PrecedenceAcyclic (the (DecEq Nat) %search) openEnd
openPrecedenceAcyclic n (PrecedenceOne edge) = openNoPrecedence n n edge
openPrecedenceAcyclic n (PrecedenceMore {middle} edge _) = openNoPrecedence n middle edge

0 openNoSupportPath : (m, n : Nat) ->
  SupportPath (the (DecEq Nat) %search) openEnd m n -> Void
openNoSupportPath m n (SupportPathOne edge) = openNoSupportEdge m n edge
openNoSupportPath m n (SupportPathMore {middle} edge _) = openNoSupportEdge m middle edge

public export
0 openSupportWellFounded : SupportWellFounded (the (DecEq Nat) %search) openEnd
openSupportWellFounded n = openNoSupportPath n n

public export
0 openSupportOrder : SupportEnumeration openEnd [0]
openSupportOrder = MkSupportEnumeration {state = openEnd} {order = [0]}
  (UniqueCons uninhabited UniqueNil) (\n => snd (openSupportRoster n))
  (\n => fst (openSupportRoster n)) (\m, n, _, _, path => void (openNoSupportPath m n path))

-- A repair to the *statement*: keep orchestration order and registration
-- scopes, but replace unconditional root priority by guard-preserving
-- local transpositions. In a precedence presentation, retain birth ->
-- controls and Remove -> next conflicting birth edges (including births
-- inside iterations). There is no global repaired confluence claim here.
-- On this trace those edges admit the original schedule with one open
-- episode in support order, and necessarily prohibit hoisting the late root.

public export
data CommandsScoped : List Nat -> List Nat -> List PaperEvent -> Type where
  EndScope : {0 roots, seen : List Nat} -> CommandsScoped roots seen []
  ScopedInput : {0 roots, seen : List Nat} -> {0 cmd : Command} -> {0 rest : List PaperEvent} ->
    Either (Elem (commandActor cmd) roots) (Elem (commandActor cmd) seen) ->
    CommandsScoped roots seen rest -> CommandsScoped roots seen (Input cmd :: rest)
  ScopedLife : {0 roots, seen : List Nat} -> {0 event : PaperEvent} -> {0 rest : List PaperEvent} ->
    isCommand event = False ->
    CommandsScoped roots (registeredNames [event] ++ seen) rest -> CommandsScoped roots seen (event :: rest)

public export
0 checkedOpenCommandScope : CommandsScoped (externalBirths openCommands) [] openEvents
checkedOpenCommandScope = ScopedInput (Left Here) (ScopedLife Refl (ScopedLife Refl
  (ScopedInput (Right Here) (ScopedInput (Right Here)
  (ScopedInput (Left (There Here)) (ScopedInput (Left (There Here)) EndScope))))))

0 anyUnloadAt : (front, rest : List PaperEvent) -> (n : Nat) -> (child : Maybe Nat) ->
  hasUnload (front ++ UnloadAt n child :: rest) = True
anyUnloadAt [] _ _ _ = Refl
anyUnloadAt (UnloadAt _ _ :: _) _ _ _ = Refl
anyUnloadAt (Input _ :: front) rest n child = anyUnloadAt front rest n child
anyUnloadAt (BeginAt _ :: front) rest n child = anyUnloadAt front rest n child
anyUnloadAt (FinishWithRegistration _ _ :: front) rest n child = anyUnloadAt front rest n child
anyUnloadAt (FinishMarker _ :: front) rest n child = anyUnloadAt front rest n child
anyUnloadAt (AbortAt _ :: front) rest n child = anyUnloadAt front rest n child
anyUnloadAt (DivertWithRegistration _ _ :: front) rest n child = anyUnloadAt front rest n child
anyUnloadAt (RaiseAt _ :: front) rest n child = anyUnloadAt front rest n child
anyUnloadAt (LeaveAt _ :: front) rest n child = anyUnloadAt front rest n child

public export
0 openAccumulatorProvenance : InversesFromOwnRegistration openEvents
openAccumulatorProvenance front rest n child split = void (falseNotTrueHere
  (trans (sym openNoClosingEpisode) (trans (cong hasUnload split) (anyUnloadAt front rest n child))))

public export
0 openRegistrarInverse : generatedInverseAt openEvents 0 = Just 1
openRegistrarInverse = Refl

0 sameParents : (parent : Parent Nat) ->
  ParentRelatedBy (identityNameBijection {name = Nat}) parent parent
sameParents Root = RootsRelated
sameParents (ChildOf _) = ChildrenRelated Refl

0 mapIdentityList : {0 a : Type} -> (xs : List a) -> map Prelude.id xs = xs
mapIdentityList [] = Refl
mapIdentityList (head :: tail) = cong (head ::) (mapIdentityList tail)

0 sameLifecycle : {0 deps : List Bool} -> {0 p : CoeffectSpec Bool} ->
  (life : Lifecycle Bool (const Unit) Unit Unit Nat deps p) ->
  LifecycleRelatedBy (identityNameBijection {name = Nat}) life life
sameLifecycle (Inactive _) = RenamedInactive Refl
sameLifecycle (Reloading _ accumulator view) =
  RenamedReloading Refl (\input => localStateRuntimeReflexive (accumulator input))
    (mapIdentityList (viewProviders view))
sameLifecycle (Active accumulator view) =
  RenamedActive {error = Unit} (\input => localStateRuntimeReflexive (accumulator input))
    (mapIdentityList (viewProviders view))
sameLifecycle (Unloading accumulator view _) =
  RenamedUnloading (\input => localStateRuntimeReflexive (accumulator input))
    (mapIdentityList (viewProviders view)) Refl

0 sameMaybeFiber : (fiber : Maybe (Fiber Nat Bool (const Unit) Unit Unit)) ->
  MaybeFiberRelatedBy (identityNameBijection {name = Nat}) fiber fiber
sameMaybeFiber Nothing = RenamedAbsent
sameMaybeFiber (Just (MkFiber component parent retired table life)) = RenamedPresent
  (RenamedFibers parent parent retired retired table table life life
    (sameParents parent) Refl (sameLifecycle life))

0 mapIdentityMaybe : {0 a : Type} -> (x : Maybe a) -> map Prelude.id x = x
mapIdentityMaybe Nothing = Refl
mapIdentityMaybe (Just _) = Refl

public export
0 repairedOpenReaches : EndpointAfterWithdrawal (withdrawnNames checkedOpenEvents)
  identityNameBijection openEnd openEnd openEvents openEvents
repairedOpenReaches = MkEndpointAfterWithdrawal
  {dropped = withdrawnNames checkedOpenEvents} {rho = identityNameBijection}
  {source = openEnd} {target = openEnd} {sourceTape = openEvents} {targetTape = openEvents}
  Refl (\_, _ => Refl)
  (\n, _ => sameMaybeFiber (lookupFiber n (registry openEnd)))
  (\n, _ => mapIdentityMaybe (generatedInverseAt openEvents n))

||| Part (2) on the literal "two such [canonical] sequences" reading has
||| no pair on this input. This is not a refutation of canonical endpoint
||| uniqueness: there is no canonical schedule to compare.
public export
0 literalPart2OnOpen : (left, right : Paper73CanonicalResult) ->
  (rho : NameBijection Nat ** EndpointAfterWithdrawal [] rho (canonicalEnd left)
    (canonicalEnd right) (canonicalTape left) (canonicalTape right))
literalPart2OnOpen left right = void (paperThm73Part1Refuted left)

-- On the exact-original-endpoint reading, the open example does not give
-- divergence either. With these five literal commands, Retire(1) requires
-- the one registrar to have begun and finished with draw 1. Nothing ever
-- retires the registrar; no component can supply True, so neither plugin
-- begins; and no further lifecycle step is enabled. Thus the same-input
-- episode and the last three commands leave the same endpoint, with the
-- same remembered generated inverse (openRegistrarInverse). This argument
-- concerns only the open trace: paperEndpointRefuted above is the separate
-- closed-episode counterexample to the global exact-original-endpoint claim.

public export
registrationLanded : PaperState
registrationLanded = extendMap (OInsert 1 (ChildOf 0) plugin) registrationCut

public export
0 openRegistrationYields : iterateAt (iteratorFor 0 Registrar) 1 registrationCut =
  Right (Yielded registrationLanded (retireRegistered 1) Nothing)
openRegistrationYields = Refl

||| Same registering iteration at probes with no parent, a nonfresh draw,
||| and a reserved key, respectively. All three are non-yields.
public export
0 openRegistrationGuardFailures :
  ( iterateAt (iteratorFor 0 Registrar) 1 paperEmpty = Left ()
  , iterateAt (iteratorFor 0 Registrar) 0 registrationCut = Left ()
  , (drawn : Nat) -> iterateAt (iteratorFor 0 Registrar) drawn (DPair.fst rootFrontRun) = Left () )
openRegistrationGuardFailures = (Refl, Refl, \_ => Refl)

public export
0 openRegistrationRetiresDraw : retireRegistered 1 registrationLanded =
  Just (extendMap (ORetire 1) registrationLanded)
openRegistrationRetiresDraw = Refl

0 registrationUndoTables : (n : Nat) ->
  bindings (effectTables (projectEffectState (extendMap (ORetire 1) registrationLanded)) n) =
  bindings (effectTables (projectEffectState registrationCut) n)
registrationUndoTables Z = Refl
registrationUndoTables (S Z) = Refl
registrationUndoTables (S (S _)) = Refl

||| Def. 47/51's inverse witness at the concrete application. It restores
||| the exact effect projection, not the registry: the just-registered entry
||| has become a retired vestige. The actual open trace never runs this inverse.
public export
0 openRegistrationRecovery : EffectStateRelated {name = Nat} {key = Bool} {value = const Unit}
  {world = Unit} (the (DecEq Bool) %search)
  (projectEffectState (extendMap (ORetire 1) registrationLanded)) (projectEffectState registrationCut)
openRegistrationRecovery = MkEffectStateRelated
  {left = projectEffectState (extendMap (ORetire 1) registrationLanded)}
  {right = projectEffectState registrationCut} Refl registrationUndoTables
