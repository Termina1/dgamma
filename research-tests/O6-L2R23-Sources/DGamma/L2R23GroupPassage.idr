module DGamma.L2R23GroupPassage

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R21Group
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23TailReplay
import Data.Bool
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The crossed retire is internal because its actual native source looks
||| up a child of the owner; a raw action tag alone does not establish this.
export
0 retireNonExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} ->
  {source, end : SystemState name key value world error} ->
  (step : ForeignRetire name key world error value ne ke root owner source end) ->
  RootOrchestrationStep ne (foreignRetireEdge step) -> Void
retireNonExternal {ne} {owner} {source} step external =
  case trans (sym (rootInputHasNoPhaseOwner ne (foreignRetireEdge step) external))
    (rewrite retireFound step in cong phaseParentOwner (retireParent step)) of
    Refl impossible

||| Frame the actual adjacent square by a literally common checked prefix
||| and a replayed continuation. Earlier roots are matched in the prefix;
||| neither the selected root nor any later input is skipped.
export
0 nativeRetireSquareFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root, owner : name) -> (comp : Component key value world error) ->
  {initial, source, mid, oldBorn, oldEnd, newEnd : SystemState name key value world error} ->
  {oldSuffix : Transitions oldBorn oldEnd} ->
  (pre : Transitions initial source) ->
  (crossed : ForeignRetire name key world error value ne ke root owner source mid) ->
  (0 oldCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) mid = Just (OInsertTag, oldBorn)) ->
  (pair : RootRetireSwap name key world error value ne ke root owner comp {oldEnd = oldBorn} crossed) ->
  {newSuffix : Transitions (swappedLocalEnd pair) newEnd} ->
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldSuffix) ->
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value newSuffix) ->
  (0 suffixWords : nativeActionWord oldTrail = nativeActionWord newTrail) ->
  (0 suffixExternal : SameExternalOrchestration ne oldSuffix newSuffix) ->
  (NativeRootPassage name key world error value
     (appendTransitions pre (MoreTransitions (foreignRetireEdge crossed)
       (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) oldSuffix)))
     (appendTransitions pre (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck pair))
       (MoreTransitions (foreignRetireEdge (swappedRetire pair)) newSuffix))),
   SameExternalOrchestration ne
     (appendTransitions pre (MoreTransitions (foreignRetireEdge crossed)
       (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) oldSuffix)))
     (appendTransitions pre (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck pair))
       (MoreTransitions (foreignRetireEdge (swappedRetire pair)) newSuffix))))
nativeRetireSquareFrame ne ke root owner comp {source} {mid} {oldBorn} {oldSuffix}
  pre crossed oldCheck pair {newSuffix} oldTrail newTrail suffixWords suffixExternal =
  (MkNativeRootPassage root comp (ORetire (retiredChild crossed)) source mid oldBorn
    (earlyRootState pair) (swappedLocalEnd pair) pre (foreignRetireEdge crossed) oldRoot newRoot
    (foreignRetireEdge (swappedRetire pair)) oldSuffix newSuffix oldTrail newTrail
    Refl (cong ORetire (swappedChildExact pair)) Refl Refl Refl Refl suffixWords,
   sameExternalAppendSpike ne (sameExternalOrchestrationReflexiveSpike ne pre)
    (SkipLeftInternal (foreignRetireEdge crossed) (MoreTransitions oldRoot oldSuffix) (retireNonExternal crossed)
      (MatchExternalInput (OInsert root Root comp) oldRoot oldSuffix (RootInsertStep Refl)
        newRoot (MoreTransitions (foreignRetireEdge (swappedRetire pair)) newSuffix) (RootInsertStep Refl) Refl Refl
        (SkipRightInternal (foreignRetireEdge (swappedRetire pair)) newSuffix (retireNonExternal (swappedRetire pair)) suffixExternal))))
  where
    0 oldRoot : Transition mid oldBorn
    oldRoot = Fired ne ke (OInsert root Root comp) OInsertTag oldCheck
    0 newRoot : Transition source (earlyRootState pair)
    newRoot = Fired ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck pair)

||| The crossed pair and the copied later group are parts of one produced
||| native path step. All projections refer to the same reached chain.
public export
record GroupPassageResult (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (root, owner : name) (comp : Component key value world error)
  {historicalStart, boundary, initial, source, mid, oldBorn, oldEnd : SystemState name key value world error}
  {history : Transitions historicalStart boundary} (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (pre : Transitions initial source)
  (crossed : ForeignRetire name key world error value ne ke root owner source mid)
  (0 oldCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) mid = Just (OInsertTag, oldBorn))
  (oldSuffix : Transitions oldBorn oldEnd) where
  constructor MkGroupPassageResult
  movedPair : RootRetireSwap name key world error value ne ke root owner comp {oldEnd = oldBorn} crossed
  movedContinuation : NativeGroupReplay name key world error value ne ke owner {current = swappedLocalEnd movedPair} base oldSuffix
  0 movedPassage : NativeRootPassage name key world error value
    (appendTransitions pre (MoreTransitions (foreignRetireEdge crossed)
      (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) oldSuffix)))
    (appendTransitions pre (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck movedPair))
      (MoreTransitions (foreignRetireEdge (swappedRetire movedPair)) (copiedGroupTrace movedContinuation))))
  0 movedExternal : SameExternalOrchestration ne
    (appendTransitions pre (MoreTransitions (foreignRetireEdge crossed)
      (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag oldCheck) oldSuffix)))
    (appendTransitions pre (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck movedPair))
      (MoreTransitions (foreignRetireEdge (swappedRetire movedPair)) (copiedGroupTrace movedContinuation))))

||| Cross one actual child Retire without exchanging roots. All later
||| insertions and controls are rebuilt from their original native payloads
||| and the local square's produced pointwise endpoint.
export
0 passWithLaterBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root, owner : name) -> (comp : Component key value world error) ->
  {historicalStart, boundary, initial, source, mid, oldBorn, oldEnd : SystemState name key value world error} ->
  {history : Transitions historicalStart boundary} -> (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  {oldSuffix : Transitions oldBorn oldEnd} ->
  (pre : Transitions initial source) ->
  (crossed : ForeignRetire name key world error value ne ke root owner source mid) ->
  (0 oldCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) mid = Just (OInsertTag, oldBorn)) ->
  (later : OrderedGroupTail ne ke owner base oldSuffix) ->
  GroupPassageResult name key world error value ne ke root owner comp base pre crossed oldCheck oldSuffix
passWithLaterBirths {name} {key} {world} {error} {value} ne ke root owner comp base pre crossed oldCheck later =
  continue (swapForeignRetire ne ke root owner comp crossed oldCheck)
  where
    0 finish : (pair : RootRetireSwap name key world error value ne ke root owner comp {oldEnd = oldBorn} crossed) ->
      (replayed : NativeGroupReplay name key world error value ne ke owner {current = swappedLocalEnd pair} base oldSuffix) ->
      GroupPassageResult name key world error value ne ke root owner comp base pre crossed oldCheck oldSuffix
    finish pair replayed = case nativeRetireSquareFrame ne ke root owner comp pre crossed oldCheck pair
      (orderedTailTrail later) (orderedTailTrail (copiedGroupRun replayed))
      (trans (trailChainWord (orderedTailTrail later))
        (trans (copiedGroupWord replayed) (sym (trailChainWord (orderedTailTrail (copiedGroupRun replayed))))))
      (copiedGroupExternal replayed) of
      (native, external) => MkGroupPassageResult pair replayed native external
    0 continue : (pair : RootRetireSwap name key world error value ne ke root owner comp {oldEnd = oldBorn} crossed) ->
      GroupPassageResult name key world error value ne ke root owner comp base pre crossed oldCheck oldSuffix
    continue pair = finish pair (replayNativeGroup ne ke (swappedLocalEnd pair) later (swappedLocalEndpoint pair)
      (checkedActionTargetValid ne ke (ORetire (retiredChild (swappedRetire pair))) (earlyRootState pair)
        (swappedLocalEnd pair) ORetireTag (retireChecked (swappedRetire pair))))

||| A replayed Retire before a later native birth changes the physical
||| offset, not release history or membership in the shared history.
export
0 observeRetireBeforeGroup : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} ->
  {initial, boundary, source, mid, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {later : Transitions mid last} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre} ->
  (step : ForeignRetire name key world error value ne ke root owner source mid) ->
  ObservedGroupTail name key world error value ne ke base later ->
  ObservedGroupTail name key world error value ne ke base (MoreTransitions (foreignRetireEdge step) later)
observeRetireBeforeGroup {source} {later} step (MkObservedGroupTail tail silent index) =
  MkObservedGroupTail
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (foreignRetireEdge step) later tail)
    (\observing, offset, bound => rewrite andFalseFalse (offset < bound) in silent observing (S offset) bound)
    (\offset, entry, member => case index (S offset) entry member of
      (laterBound, absent) => (lteSuccLeft laterBound, absent))

||| Rebuild native catalog and release capital for the moved schedule.
||| The Retire may now be in front of a surviving later birth; it shifts
||| that tail's observed offsets and is never treated as another release.
export
0 reachedGroupMoveTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {n : Nat} ->
  {comp : Component key value world error} ->
  {historyFirst, boundary, initial, first, cut, oldCut, oldBorn, oldEnd : SystemState name key value world error} ->
  {history : Transitions historyFirst boundary} -> {previous : Transitions first cut} ->
  {pre : Transitions initial cut} -> {post : Transitions oldBorn oldEnd} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {crossed : ForeignRetire name key world error value ne ke root owner cut oldCut} ->
  {0 oldCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) oldCut = Just (OInsertTag, oldBorn)} ->
  (past : RetireSpine ne ke root owner n previous) ->
  (0 skip : (bound : Nat) -> scanReleaseOrdinals ne ke comp 0 bound base = []) ->
  (hop : GroupPassageResult name key world error value ne ke root owner comp base pre crossed oldCheck post) ->
  ObservedGroupTail name key world error value ne ke base
    (appendTransitions previous
      (MoreTransitions (Fired ne ke (OInsert root Root comp) OInsertTag (swappedRootCheck (movedPair hop)))
        (MoreTransitions (foreignRetireEdge (swappedRetire (movedPair hop))) (copiedGroupTrace (movedContinuation hop)))))
reachedGroupMoveTail {ne} {ke} {root} {owner} {comp} {base} past skip (MkGroupPassageResult pair replayed native external) =
  observeDelayedBirth {nameEq = ne} {keyEq = ke} {root} {owner} {base} comp past (swappedRootCheck pair) skip
    (observeRetireBeforeGroup (swappedRetire pair) (observeGroupTail (copiedGroupRun replayed)))

||| Every root in the reached native schedule gets its structurally derived
||| phase, including later roots beyond the displaced child. The actual
||| seed and literal release history are unchanged.
export
0 reachedGroupMovePhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, seed, owner : name} -> {n : Nat} ->
  {comp, seedComp : Component key value world error} ->
  {initial, boundary, afterSeed, cut, oldCut, oldBorn, oldEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {previous : Transitions afterSeed cut} ->
  {pre : Transitions initial cut} -> {post : Transitions oldBorn oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, afterSeed)) ->
  {crossed : ForeignRetire name key world error value ne ke root owner cut oldCut} ->
  {0 oldCheck : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) oldCut = Just (OInsertTag, oldBorn)} ->
  (past : RetireSpine ne ke root owner n previous) ->
  (0 skip : (bound : Nat) -> scanReleaseOrdinals ne ke comp 0 bound base = []) ->
  (hop : GroupPassageResult name key world error value ne ke root owner comp base pre crossed oldCheck post) ->
  RetireSchedulePhaseFamily ne ke
    (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck (reachedGroupMoveTail past skip hop))
reachedGroupMovePhases {ne} {ke} {seed} {seedComp} base ready seedCheck past skip hop entry member forced =
  snd (arbitraryGroupPhases {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
    base ready seedCheck (reachedGroupMoveTail past skip hop) entry member)
