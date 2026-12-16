module DGamma.L2R18HistoryCut

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R10PhaseScan
import DGamma.L2R11PhaseDecode
import DGamma.L2R15PhaseHistory
import Data.Bool
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A lifecycle strictly inside the authentic prefix BEFORE the release.
||| The constructor retains the actual edge and its action proofs.
public export
data EarlierNativeLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (actor : name) -> {first, end : SystemState name key value world error} ->
  Transitions first end -> Type where
  EarlierLifeHere : {name, key, world, error : Type} -> {value : key -> Type} ->
    {actor : name} -> {first, middle, end : SystemState name key value world error} ->
    (step : Transition first middle) -> (rest : Transitions middle end) ->
    (0 lifecycle : isLifecycleAction (transitionAction step) = True) ->
    (0 owned : actionOwner (transitionAction step) = actor) ->
    EarlierNativeLife actor (MoreTransitions step rest)
  EarlierLifeThere : {name, key, world, error : Type} -> {value : key -> Type} ->
    {actor : name} -> {first, middle, end : SystemState name key value world error} ->
    (step : Transition first middle) -> {rest : Transitions middle end} ->
    EarlierNativeLife actor rest -> EarlierNativeLife actor (MoreTransitions step rest)

||| Splits only the prefix preceding the actual release. The suffix of that
||| prefix begins just after the last reset and includes an earlier life.
public export
record NativeHistoryCut
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (actor : name)
  {first, releaseSource : SystemState name key value world error}
  (beforeRelease : Transitions first releaseSource) where
  constructor MkNativeHistoryCut
  historyStart : SystemState name key value world error
  historyOutside : Transitions first historyStart
  historyInside : Transitions historyStart releaseSource
  0 historySplit : appendTransitions historyOutside historyInside = beforeRelease
  0 historyOwned : ActorLifecycleOnlyExtended nameEq actor historyInside
  0 historyEarlierLife : EarlierNativeLife actor historyInside

||| While folding back from the release, a run is open until the first
||| encountered reset. In an open run False incoming history forces life
||| inside the current prefix; True may still have come from outside it.
public export
data NativePrefixHistory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) -> (seen : Bool) ->
  {first, releaseSource : SystemState name key value world error} ->
  Transitions first releaseSource -> Type where
  NativeRunOpen : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {actor : name} -> {seen : Bool} ->
    {first, releaseSource : SystemState name key value world error} ->
    {pre : Transitions first releaseSource} ->
    (0 owned : ActorLifecycleOnlyExtended nameEq actor pre) ->
    (0 lifeIfNeeded : (0 noIncomingLife : seen = False) -> EarlierNativeLife actor pre) ->
    NativePrefixHistory nameEq actor seen pre
  NativeRunClosed : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {actor : name} -> {seen : Bool} ->
    {first, releaseSource : SystemState name key value world error} ->
    {pre : Transitions first releaseSource} ->
    NativeHistoryCut name key world error value nameEq actor pre ->
    NativePrefixHistory nameEq actor seen pre

||| Prefix a discarded edge without changing the selected core.
export
0 prefixBeforeHistoryCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, middle, releaseSource : SystemState name key value world error} ->
  {pre : Transitions middle releaseSource} -> (step : Transition first middle) ->
  NativeHistoryCut name key world error value nameEq actor pre ->
  NativeHistoryCut name key world error value nameEq actor (MoreTransitions step pre)
prefixBeforeHistoryCut step (MkNativeHistoryCut start outer inner split owned life) =
  MkNativeHistoryCut start (MoreTransitions step outer) inner (cong (MoreTransitions step) split) owned life

||| Back-propagate the False incoming-history requirement through one owned
||| event. The flag is observed at the native action; no Boolean converse.
export
0 earlierLifeAtOwnedHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, releaseSource : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (step : Transition first middle) -> (pre : Transitions middle releaseSource) ->
  (action : Action name key value world error) ->
  (0 actual : transitionAction step = action) ->
  (0 owned : phaseActionOwner nameEq first action = Just actor) ->
  (seen, flag : Bool) -> (0 observed : isLifecycleAction action = flag) ->
  (0 tailLife : (0 noIncoming : (seen || flag) = False) -> EarlierNativeLife actor pre) ->
  (0 noIncoming : seen = False) -> EarlierNativeLife actor (MoreTransitions step pre)
earlierLifeAtOwnedHead nameEq actor step pre action actual owned False False observed tailLife Refl =
  EarlierLifeThere step (tailLife Refl)
earlierLifeAtOwnedHead {first} nameEq actor step pre action actual owned False True observed tailLife Refl =
  EarlierLifeHere step pre (trans (cong isLifecycleAction actual) observed)
    (trans (cong actionOwner actual) (phaseLifeOwnerDecoded nameEq actor first action owned observed))

||| Grow the open core, or leave the later reset's cut untouched. The
||| ownership decoder consults the real native lookup for child controls.
export
0 growOwnedNativeRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, releaseSource : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (step : Transition first middle) -> (pre : Transitions middle releaseSource) ->
  (action : Action name key value world error) ->
  (0 actual : transitionAction step = action) ->
  (0 owned : phaseActionOwner nameEq first action = Just actor) ->
  (seen : Bool) ->
  NativePrefixHistory nameEq actor (seen || isLifecycleAction action) pre ->
  NativePrefixHistory nameEq actor seen (MoreTransitions step pre)
growOwnedNativeRun nameEq actor step pre action actual owned seen (NativeRunOpen extended life) =
  NativeRunOpen (phaseActionExtended nameEq actor step pre action actual owned extended)
    (earlierLifeAtOwnedHead nameEq actor step pre action actual owned seen (isLifecycleAction action) Refl life)
growOwnedNativeRun nameEq actor step pre action actual owned seen (NativeRunClosed cut) =
  NativeRunClosed (prefixBeforeHistoryCut step cut)

||| When a reset first closes the run, its tail has False incoming history,
||| so that tail itself must contain a lifecycle. Earlier resets only extend
||| the discarded prefix; they cannot alter the chosen start.
export
0 closeNativeRunAtReset : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, releaseSource : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {actor : name} -> {seen : Bool} ->
  (step : Transition first middle) -> (pre : Transitions middle releaseSource) ->
  NativePrefixHistory nameEq actor False pre ->
  NativePrefixHistory nameEq actor seen (MoreTransitions step pre)
closeNativeRunAtReset {middle} step pre (NativeRunOpen extended life) =
  NativeRunClosed (MkNativeHistoryCut middle (MoreTransitions step NoTransitions)
    pre Refl extended (life Refl))
closeNativeRunAtReset step pre (NativeRunClosed cut) =
  NativeRunClosed (prefixBeforeHistoryCut step cut)

||| Align the decoded history against the ACTUAL native decomposition at
||| the release. Recursion follows its pre-release transitions; the indexed
||| snapshot trail forces each head to be that very transition.
export
0 nativePrefixFromHistory : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, releaseSource, releaseTarget, finalState : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (pre : Transitions first releaseSource) -> (releaseStep : Transition releaseSource releaseTarget) ->
  (post : Transitions releaseTarget finalState) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
    (appendTransitions pre (MoreTransitions releaseStep post))) ->
  (seen : Bool) ->
  (0 path : PhaseHistoryPath actor seen (transitionCount pre) (phaseEvents nameEq trail)) ->
  NativePrefixHistory nameEq actor seen pre
nativePrefixFromHistory nameEq actor NoTransitions releaseStep post trail seen path =
  emptyPrefix (phaseEvents nameEq trail) seen path
  where
    0 emptyPrefix : (events : List (Maybe name, Bool)) -> (seen : Bool) ->
      (0 atRelease : PhaseHistoryPath actor seen 0 events) ->
      NativePrefixHistory nameEq actor seen (NoTransitions {state = releaseSource})
    emptyPrefix _ _ (HistoryRelease owned) = NativeRunOpen ExtendedLifecycleEnd (\impossibleSeen => absurd impossibleSeen)
nativePrefixFromHistory nameEq actor (MoreTransitions _ pre) releaseStep post
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) _ later)
  seen (HistoryOwned owned path) =
  growOwnedNativeRun nameEq actor (Fired ne ke action tag checked) pre action Refl owned seen
    (nativePrefixFromHistory nameEq actor pre releaseStep post later (seen || isLifecycleAction action) path)
nativePrefixFromHistory nameEq actor (MoreTransitions _ pre) releaseStep post
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) _ later)
  seen (HistoryReset path) =
  closeNativeRunAtReset (Fired ne ke action tag checked) pre
    (nativePrefixFromHistory nameEq actor pre releaseStep post later False path)

||| At the actual initial False history an open run necessarily contains its
||| own earlier life; if there was a reset, keep the already selected cut.
export
0 closeInitialNativeRun : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, releaseSource : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {actor : name} ->
  (pre : Transitions first releaseSource) -> NativePrefixHistory nameEq actor False pre ->
  NativeHistoryCut name key world error value nameEq actor pre
closeInitialNativeRun {first} pre (NativeRunOpen extended life) =
  MkNativeHistoryCut first NoTransitions pre Refl extended (life Refl)
closeInitialNativeRun pre (NativeRunClosed cut) = cut

||| Select an actual start using scanner acceptance at the release count.
||| The only transport into the recursive alignment uses the authentic
||| indexed trace split, not equality of events or action words.
export
0 selectReleaseHistoryCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, releaseSource, releaseTarget, finalState : SystemState name key value world error} ->
  {global : Transitions first finalState} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (pre : Transitions first releaseSource) -> (releaseStep : Transition releaseSource releaseTarget) ->
  (post : Transitions releaseTarget finalState) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (0 actual : appendTransitions pre (MoreTransitions releaseStep post) = global) ->
  (0 accepted : phaseReleaseCheck nameEq actor 0 (transitionCount pre) False (phaseEvents nameEq trail) = True) ->
  NativeHistoryCut name key world error value nameEq actor pre
selectReleaseHistoryCut nameEq actor pre releaseStep post trail Refl accepted =
  case phaseReleaseHistoryDecoded nameEq actor (phaseEvents nameEq trail) 0 (transitionCount pre) False accepted of
    (distance ** (exact, path)) =>
      closeInitialNativeRun pre (nativePrefixFromHistory nameEq actor pre releaseStep post trail False
        (replace {p = \offset => PhaseHistoryPath actor False offset (phaseEvents nameEq trail)} exact path))
