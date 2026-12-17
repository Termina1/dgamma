module DGamma.CP5ReachedProjectionTape

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRootProjection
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
  0 retainedOccurrences : ReachedRetainedWord ne ke withdrawn site original projectedSlots
  0 projectedWord : CanonicalWord ne ke (map slotAction projectedSlots) projectedTape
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
  MkReachedProjectionTape start NoTransitions [] RetainedEnd WordEnd Refl () TraceComponentsTotalEnd frame ambient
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
          MkReachedProjectionTape end tape slots retained word safe licenses checkedTotal frameEnd ambientEnd =>
            MkReachedProjectionTape end tape slots (RetainedSkip omitted retained) word safe licenses checkedTotal frameEnd ambientEnd
    ProjectionKeeps next checked licensed headSafe kept nextFrame nextAmbient =>
      case projectReachedTape ne ke protocol withdrawn (S site) next aligned disciplined totality facts
        (checkedActionTargetValid ne ke action before middle tag fires)
        (checkedActionTargetValid ne ke action start next tag checked) quietEnd outside nextAmbient nextFrame of
          MkReachedProjectionTape end tape slots retained word safe licenses checkedTotal frameEnd ambientEnd =>
            MkReachedProjectionTape end (MoreTransitions (Fired ne ke action tag checked) tape) (reachedSlot ne site before action :: slots)
              (RetainedTake kept retained) (WordStep action tag checked tape word)
              (rewrite headSafe in safe) (licensed, licenses)
              (TraceComponentsTotalStep (Fired ne ke action tag checked) tape
                (projectedBoundaryTotal {ne} {ke} (nextFrame (actionOwner action)) originalTotal) checkedTotal) frameEnd ambientEnd
