module DGamma.CP5ReachedProjectionTape

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ReachedProjectionCopied
import DGamma.CP5ReachedProjectionHead
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionRows
import DGamma.CP5ReachedProjectionRules
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Slots are numbered by retained source order for the physical checker;
||| the semantic priority is read separately from root anchors, registered
||| child paths, and program-local copy numbers.
public export
0 reachedRole :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> Nat -> SystemState name key value world error ->
  Action name key value world error -> SlotRole name
reachedRole ne site before (OInsert _ Root _) = RootInputSlot
reachedRole ne site before (OInsert _ (ChildOf parent) _) = RegistrationSlot parent site
reachedRole ne site before action@(ORetire _) = if rootCommand ne before action then RootInputSlot else GeneratedControlSlot
reachedRole ne site before action@(ORemove _) = if rootCommand ne before action then RootInputSlot else GeneratedControlSlot
reachedRole ne site before _ = ActivationSlot 0

public export
0 reachedSlot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> Nat -> SystemState name key value world error ->
  Action name key value world error -> GuardSlot name key world error value
reachedSlot ne site before action = MkGuardSlot (reachedRole ne site before action) 0 action

export
0 reachedSlotRootFlag :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (site : Nat) -> (before : SystemState name key value world error) -> (action : Action name key value world error) ->
  chainRole RootChain (slotRole (reachedSlot ne site before action)) = rootCommand ne before action
reachedSlotRootFlag ne site before (OInsert _ Root _) = Refl
reachedSlotRootFlag ne site before (OInsert _ (ChildOf _) _) = Refl
reachedSlotRootFlag ne site before (ORetire n) with (rootCommand ne before (ORetire n))
  reachedSlotRootFlag ne site before (ORetire n) | True = Refl
  reachedSlotRootFlag ne site before (ORetire n) | False = Refl
reachedSlotRootFlag ne site before (ORemove n) with (rootCommand ne before (ORemove n))
  reachedSlotRootFlag ne site before (ORemove n) | True = Refl
  reachedSlotRootFlag ne site before (ORemove n) | False = Refl
reachedSlotRootFlag ne site before (LBegin _) = Refl
reachedSlotRootFlag ne site before (LAdvance _) = Refl
reachedSlotRootFlag ne site before (LLeave _) = Refl
reachedSlotRootFlag ne site before (LDivert _) = Refl
reachedSlotRootFlag ne site before (LUnload _) = Refl

0 rootOfProjectedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {withdrawn : List name} -> {actor : name} -> {kept : Type} ->
  {old, next : Maybe (Fiber name key value world error)} ->
  ProjectedRow withdrawn actor kept old next -> Not (Elem actor withdrawn) ->
  isRoot (map fiberParent old) = isRoot (map fiberParent next)
rootOfProjectedRow NeverPresent _ = Refl
rootOfProjectedRow (Withdrawn drops) survives = void (survives drops)
rootOfProjectedRow (ProjectedIdle {row = MkFiber _ _ _ _ _} _ _) _ = Refl
rootOfProjectedRow (ProjectedLive _ _ (SameRuntimeRow _)) _ = Refl

0 keptRootFlag :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  {before, middle, final, projected : SystemState name key value world error} ->
  {original : Transitions before final} -> {rest : Transitions middle final} ->
  (action : Action name key value world error) -> CutProjection ne ke withdrawn original projected ->
  KeepsNativeHead ne ke withdrawn rest action -> rootCommand ne projected action = rootCommand ne before action
keptRootFlag ne ke (ORetire actor) frame survives = sym (rootOfProjectedRow (frame actor) survives)
keptRootFlag ne ke (ORemove actor) frame survives = sym (rootOfProjectedRow (frame actor) survives)
keptRootFlag ne ke (OInsert _ Root _) frame _ = Refl
keptRootFlag ne ke (OInsert _ (ChildOf _) _) frame _ = Refl
keptRootFlag ne ke (LBegin _) frame _ = Refl
keptRootFlag ne ke (LAdvance _) frame _ = Refl
keptRootFlag ne ke (LLeave _) frame _ = Refl
keptRootFlag ne ke (LDivert _) frame _ = Refl
keptRootFlag ne ke (LUnload _) frame _ = Refl

||| Exact ordered selection of source occurrences. Retaining a slot is not
||| just an Elem fact about the action label: repeated controls have distinct
||| native edges and the predicates are tested at their own source cuts.
public export
data ReachedRetainedWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (withdrawn : List name) -> Nat ->
  {before, final : SystemState name key value world error} -> Transitions before final ->
  List (GuardSlot name key world error value) -> Type where
  RetainedEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} -> {site : Nat} ->
    {state : SystemState name key value world error} -> ReachedRetainedWord ne ke withdrawn site (NoTransitions {state}) []
  RetainedSkip :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} -> {site : Nat} ->
    {before, middle, final : SystemState name key value world error} -> {rest : Transitions middle final} ->
    {step : Transition before middle} -> {slots : List (GuardSlot name key world error value)} ->
    (0 omitted : Not (KeepsNativeHead ne ke withdrawn rest (transitionAction step))) ->
    ReachedRetainedWord ne ke withdrawn (S site) rest slots ->
    ReachedRetainedWord ne ke withdrawn site (MoreTransitions step rest) slots
  RetainedTake :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} -> {site : Nat} ->
    {before, middle, final : SystemState name key value world error} -> {rest : Transitions middle final} ->
    {step : Transition before middle} -> {slots : List (GuardSlot name key world error value)} ->
    (0 retained : KeepsNativeHead ne ke withdrawn rest (transitionAction step)) ->
    ReachedRetainedWord ne ke withdrawn (S site) rest slots ->
    ReachedRetainedWord ne ke withdrawn site (MoreTransitions step rest)
      (reachedSlot ne site before (transitionAction step) :: slots)

||| Original-side scan facts consumed by the projection, separately from
||| the replay. The scan induction proving these uses actual original cuts.
public export
data ReachedProjectionFacts :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (withdrawn : List name) ->
  {before, final : SystemState name key value world error} -> Transitions before final -> Type where
  ProjectionFactsEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} ->
    {state : SystemState name key value world error} -> ReachedProjectionFacts ne ke withdrawn (NoTransitions {state})
  ProjectionFactsStep :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} ->
    {before, middle, final : SystemState name key value world error} -> {rest : Transitions middle final} ->
    {step : Transition before middle} ->
    (0 ambient : worldState middle = worldState before) -> (0 seed : EmptyIdleSeeds ne before) ->
    (0 scope : ReachedBirthScope ne ke withdrawn (MoreTransitions step rest) (transitionAction step)) ->
    ReachedProjectionFacts ne ke withdrawn rest ->
    ReachedProjectionFacts ne ke withdrawn (MoreTransitions step rest)

0 copiedHeadInputs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {withdrawn : List name} ->
  {before, middle, final, projected : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (fire : checkedApplyAction @{ne} @{ke} action before = Just (tag, middle)) -> (tail : Transitions middle final) ->
  CutProjection ne ke withdrawn (MoreTransitions {first = before} {middle} {finalState = final} (Fired {before} {afterState = middle} ne ke action tag fire) tail) projected ->
  ((actor : name) -> supportedActiveAt @{ne} actor final = True -> Not (Elem actor withdrawn)) ->
  KeepsNativeHead ne ke withdrawn tail action -> CopiedAdvanceInputs ne action before projected
copiedHeadInputs ne ke (LAdvance actor) {before} {middle} tag fire tail frame outside retained =
  projectedFinalRowImage frame outside actor (MkFinalEpisodeAt (InstalledStep (LAdvance actor) tag fire tail
    (lAdvanceStartsInstalled ne ke actor before middle tag (checkedActionProjects ne ke (LAdvance actor) before middle tag fire))
    (finalEpisodeInstalled retained)) (finalEpisodeActive retained))
copiedHeadInputs ne ke (OInsert _ _ _) _ _ _ _ _ _ = ()
copiedHeadInputs ne ke (ORetire _) _ _ _ _ _ _ = ()
copiedHeadInputs ne ke (ORemove _) _ _ _ _ _ _ = ()
copiedHeadInputs ne ke (LBegin _) _ _ _ _ _ _ = ()
copiedHeadInputs ne ke (LDivert _) _ _ _ _ _ _ = ()
copiedHeadInputs ne ke (LLeave _) _ _ _ _ _ _ = ()
copiedHeadInputs ne ke (LUnload _) _ _ _ _ _ _ = ()

public export
record ReachedProjectionTape
  {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (protocol : RegistrationProtocol key value world error)
  (withdrawn : List name) (site : Nat) {before, final : SystemState name key value world error}
  (original : Transitions before final) (start : SystemState name key value world error) where
  constructor MkReachedProjectionTape
  projectedEnd : SystemState name key value world error
  projectedTape : Transitions start projectedEnd
  projectedSlots : List (GuardSlot name key world error value)
  0 projectedCopiedTape : CopiedReachedTape ne ke original projectedTape
  0 retainedOccurrences : ReachedRetainedWord ne ke withdrawn site original projectedSlots
  0 projectedWord : CanonicalWord ne ke (map slotAction projectedSlots) projectedTape
  0 projectedRootFlags : rootFlags ne projectedTape = map (chainRole RootChain . slotRole) projectedSlots
  0 projectedWordSafe : cursorWordSafe projectedWord = True
  0 projectedLicenses : WordLicenses protocol projectedWord
  0 projectedTotal : TraceComponentsTotal ne ke projectedTape
  0 projectedFinalFrame : CutProjection ne ke withdrawn (NoTransitions {state = final}) projectedEnd
  0 projectedFinalAmbient : worldState projectedEnd = worldState final

||| Structural source scan. A kept step comes from checked re-execution at
||| its reached projected cut. The result records the entire retained
||| occurrence word, totality and all actual cursor licenses.
export
0 projectReachedTape :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (withdrawn : List name) -> (site : Nat) -> {before, final : SystemState name key value world error} ->
  {original : Transitions before final} -> (start : SystemState name key value world error) ->
  AlignedTransitions name key world error value ne ke original -> RegistrationDiscipline protocol ne original ->
  TraceComponentsTotal ne ke original -> ReachedProjectionFacts ne ke withdrawn original ->
  registryWellFormed @{ne} @{ke} before = True -> registryWellFormed @{ne} @{ke} start = True ->
  quiet @{ne} @{ke} final = True -> ((actor : name) -> supportedActiveAt @{ne} actor final = True -> Not (Elem actor withdrawn)) ->
  worldState start = worldState before -> CutProjection ne ke withdrawn original start ->
  ReachedProjectionTape ne ke protocol withdrawn site original start
projectReachedTape ne ke protocol withdrawn site start AlignedEnd RegistrationDisciplineEnd TraceComponentsTotalEnd
    ProjectionFactsEnd _ _ _ _ ambient frame =
  MkReachedProjectionTape start NoTransitions [] CopiedEnd RetainedEnd WordEnd Refl Refl () TraceComponentsTotalEnd frame ambient
projectReachedTape {name} {key} {world} {error} {value} ne ke protocol withdrawn site {before} {final} start
    (AlignedStep {middle} action tag fires rest aligned) (RegistrationDisciplineStep _ _ license disciplined)
    (TraceComponentsTotalStep _ _ originalTotal totality) (ProjectionFactsStep sameAmbient idleSeed scope facts)
    valid startValid quietEnd outside ambient frame =
  case the (ReachedProjectionHead {name} {key} {world} {error} {value} ne ke protocol withdrawn {afterState = middle} {final} rest start action tag)
      (projectReachedHead {name} {key} {world} {error} {value} ne ke protocol withdrawn {before} {afterState = middle} {final} {projected = start} rest startValid ambient sameAmbient outside
        action tag fires frame aligned valid quietEnd idleSeed scope license) of
    ProjectionSkips omitted nextFrame nextAmbient =>
      case projectReachedTape ne ke protocol withdrawn (S site) start aligned disciplined totality facts
        (checkedActionTargetValid ne ke action before middle tag fires) startValid quietEnd outside nextAmbient nextFrame of
          MkReachedProjectionTape end tape slots copied retained word roots safe licenses checkedTotal frameEnd ambientEnd =>
            MkReachedProjectionTape end tape slots (CopiedSkip copied) (RetainedSkip omitted retained) word roots safe licenses checkedTotal frameEnd ambientEnd
    ProjectionKeeps next checked licensed headSafe kept nextFrame nextAmbient =>
      case projectReachedTape ne ke protocol withdrawn (S site) next aligned disciplined totality facts
        (checkedActionTargetValid ne ke action before middle tag fires)
        (checkedActionTargetValid ne ke action start next tag checked) quietEnd outside nextAmbient nextFrame of
          MkReachedProjectionTape end tape slots copied retained word roots safe licenses checkedTotal frameEnd ambientEnd =>
            MkReachedProjectionTape end (MoreTransitions (Fired ne ke action tag checked) tape) (reachedSlot ne site before action :: slots)
              (CopiedTake action tag fires checked (copiedHeadInputs ne ke action tag fires rest frame outside kept) headSafe copied)
              (RetainedTake kept retained) (WordStep action tag checked tape word)
              (cong2 (::) (trans (keptRootFlag ne ke {rest} action frame kept) (sym (reachedSlotRootFlag ne site before action))) roots)
              (rewrite headSafe in safe) (licensed, licenses)
              (TraceComponentsTotalStep (Fired ne ke action tag checked) tape
                (projectedBoundaryTotal {ne} {ke} (nextFrame (actionOwner action)) originalTotal) checkedTotal) frameEnd ambientEnd
