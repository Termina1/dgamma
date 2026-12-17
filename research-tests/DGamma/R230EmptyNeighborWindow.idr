module DGamma.R230EmptyNeighborWindow

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R230SerialRootBegin
import DGamma.R230TypedFreshBegin
import DGamma.R230EmptyNeighborFinish
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A genuine production window of the returned native two-edge episode.
||| Its physical suffix is the delivered root edge, not a fictional step.
export
0 emptyNeighborWindow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor : name) ->
  (component : Component key value world error) -> (ambient : world) -> (source : Registry name key value world error) ->
  {inserted, originalEnd, originalFinished : SystemState name key value world error} ->
  (rootEdge : Transition {name} {key} {value} {world} {error} (MkSystemState {name} {key} {value} {world} {error} ambient source) inserted) ->
  (opening : BeginStep {name} {key} {value} {world} {error} nameEq keyEq actor inserted originalEnd) ->
  (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source inserted originalEnd rootEdge opening) ->
  (originalFinish : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) originalEnd = Just (LFinishTag, originalFinished)) ->
  (run : EmptyNeighborRun name key world error value nameEq keyEq root actor component ambient source inserted originalEnd originalFinished rootEdge opening crossing originalFinish) ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (MoreTransitions (beginTransition (crossingEarlyOpening crossing)) (MoreTransitions (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} nameEq keyEq (LAdvance actor) LFinishTag (completedFinish run)) (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (movedRootAfterFinish run)) NoTransitions)))
emptyNeighborWindow {name} {key} {world} {error} {value} nameEq keyEq root actor component ambient source
  rootEdge opening crossing originalFinish run =
  MkLocatedOpenEpisodeBlock (MkSystemState {name} {key} {value} {world} {error} ambient source) (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source)) (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))
    NoTransitions (crossingEarlyOpening crossing) (MoreTransitions (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} nameEq keyEq (LAdvance actor) LFinishTag (completedFinish run)) NoTransitions)
    (InstalledStep (LAdvance actor) LFinishTag (completedFinish run) NoTransitions
      (completedNeighborInstalledAtOpen run) (InstalledEnd (completedNeighborInstalledAtFinish run)))
    (ActorWithoutForcedRoots _ (CoreLifecycleStep (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} nameEq keyEq (LAdvance actor) LFinishTag (completedFinish run)) NoTransitions Refl Refl CoreLifecycleEnd))
    (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (movedRootAfterFinish run)) NoTransitions)
    NoLifecycleByEnd (NoLifecycleByStep (framedRootNativeEdge nameEq keyEq root component (movedRootAfterFinish run)) NoTransitions
      (\lifecycle, owner => case lifecycle of Refl impossible) NoLifecycleByEnd)
    (completedNeighborActiveAtFinal run) Refl

||| Matching the full literal root word on the two native three-edge paths.
||| Both active edges of the neighboring block are internal on both arms.
export
0 emptyNeighborExternal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor : name) ->
  (component : Component key value world error) -> (ambient : world) -> (source : Registry name key value world error) ->
  {inserted, originalEnd, originalFinished : SystemState name key value world error} ->
  (rootEdge : Transition {name} {key} {value} {world} {error} (MkSystemState {name} {key} {value} {world} {error} ambient source) inserted) ->
  (opening : BeginStep {name} {key} {value} {world} {error} nameEq keyEq actor inserted originalEnd) ->
  (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source inserted originalEnd rootEdge opening) ->
  (originalFinish : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) originalEnd = Just (LFinishTag, originalFinished)) ->
  (run : EmptyNeighborRun name key world error value nameEq keyEq root actor component ambient source inserted originalEnd originalFinished rootEdge opening crossing originalFinish) ->
  transitionAction rootEdge = OInsert root Root component ->
  SameExternalOrchestration nameEq (MoreTransitions rootEdge (MoreTransitions (beginTransition opening) (MoreTransitions (Fired {before = originalEnd} {afterState = originalFinished} nameEq keyEq (LAdvance actor) LFinishTag originalFinish) NoTransitions))) (MoreTransitions (beginTransition (crossingEarlyOpening crossing)) (MoreTransitions (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} nameEq keyEq (LAdvance actor) LFinishTag (completedFinish run)) (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (movedRootAfterFinish run)) NoTransitions)))
emptyNeighborExternal {name} {key} {world} {error} {value} nameEq keyEq root actor component ambient source
  {originalEnd} {originalFinished} rootEdge opening crossing originalFinish run same =
  SkipRightInternal (beginTransition (crossingEarlyOpening crossing)) _ (internal (beginTransition (crossingEarlyOpening crossing)) Refl)
    (SkipRightInternal (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} nameEq keyEq (LAdvance actor) LFinishTag (completedFinish run)) _ (internal (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} nameEq keyEq (LAdvance actor) LFinishTag (completedFinish run)) Refl)
      (MatchExternalInput (OInsert root Root component) rootEdge _ (RootInsertStep same)
        (framedRootNativeEdge nameEq keyEq root component (movedRootAfterFinish run)) NoTransitions (RootInsertStep Refl) same Refl
        (SkipLeftInternal (beginTransition opening) _ (internal (beginTransition opening) Refl)
          (SkipLeftInternal (Fired {before = originalEnd} {afterState = originalFinished} nameEq keyEq (LAdvance actor) LFinishTag originalFinish) NoTransitions (internal (Fired {before = originalEnd} {afterState = originalFinished} nameEq keyEq (LAdvance actor) LFinishTag originalFinish) Refl) SameExternalOrchestrationEnd))))
  where
    0 internal : {before, afterState : SystemState name key value world error} ->
      (edge : Transition before afterState) -> isLifecycleAction (transitionAction edge) = True ->
      RootOrchestrationStep nameEq edge -> Void
    internal edge life (RootInsertStep label) = case trans (sym (cong isLifecycleAction label)) life of Refl impossible
    internal edge life (RootRetireStep _ _ _ label) = case trans (sym (cong isLifecycleAction label)) life of Refl impossible
    internal edge life (RootRemoveStep _ _ _ label) = case trans (sym (cong isLifecycleAction label)) life of Refl impossible

||| Local physical order: returned root two, and the
||| actual returned production window starts at zero and consumes two edges.
export
0 emptyNeighborWindowCoordinates :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor : name) ->
  (component : Component key value world error) -> (ambient : world) -> (source : Registry name key value world error) ->
  {inserted, originalEnd, originalFinished : SystemState name key value world error} ->
  (rootEdge : Transition {name} {key} {value} {world} {error} (MkSystemState {name} {key} {value} {world} {error} ambient source) inserted) ->
  (opening : BeginStep {name} {key} {value} {world} {error} nameEq keyEq actor inserted originalEnd) ->
  (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source inserted originalEnd rootEdge opening) ->
  (originalFinish : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) originalEnd = Just (LFinishTag, originalFinished)) ->
  (run : EmptyNeighborRun name key world error value nameEq keyEq root actor component ambient source inserted originalEnd originalFinished rootEdge opening crossing originalFinish) ->
  (placed : LocatedActionOccurrence (OInsert root Root component) (MoreTransitions (beginTransition (crossingEarlyOpening crossing)) (MoreTransitions (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} nameEq keyEq (LAdvance actor) LFinishTag (completedFinish run)) (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (movedRootAfterFinish run)) NoTransitions))) **
    (locatedActionOrdinal placed = 2,
     transitionCount (traceBeforeBlock (emptyNeighborWindow nameEq keyEq root actor component ambient source rootEdge opening crossing originalFinish run)) = 0,
     S (transitionCount (blockBody (emptyNeighborWindow nameEq keyEq root actor component ambient source rootEdge opening crossing originalFinish run))) = 2))
emptyNeighborWindowCoordinates {name} {key} {world} {error} {value} nameEq keyEq root actor component ambient source
  rootEdge opening crossing originalFinish run =
  (MkLocatedActionOccurrence (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source)) (earlyApplicationFinal (movedRootAfterFinish run))
    (MoreTransitions (beginTransition (crossingEarlyOpening crossing)) (MoreTransitions (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborOpenRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (neighborFinishRegistry nameEq actor (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing) (crossingSnapshot crossing) source))} nameEq keyEq (LAdvance actor) LFinishTag (completedFinish run)) NoTransitions))
    (framedRootNativeEdge nameEq keyEq root component (movedRootAfterFinish run)) NoTransitions Refl Refl ** (Refl, Refl, Refl))

||| Exact typed original singleton: call N on this original forced tail and
||| call B on its actual result. Empty program refers to N's observed source
||| reader, not to an alternate evaluator result or destination premise.
export
0 typedForcedCompleteNeighbor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (foreignOwner : Not (actor = owner)) -> (foreignRoot : Not (actor = root)) ->
  (component : Component key value world error) -> (ambient : world) -> (source : Registry name key value world error) ->
  {first, next, originalEnd, originalFinished : SystemState name key value world error} ->
  (coreHead : Transition first next) -> (coreTail : Transitions next (MkSystemState {name} {key} {value} {world} {error} ambient source)) ->
  (coreAligned : AlignedTransitions name key world error value nameEq keyEq (MoreTransitions coreHead coreTail)) ->
  (absent : lookupFiber {name} {key} {value} {world} {error} @{nameEq} root source = Nothing) ->
  (rootChecked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (OInsert root Root component) (MkSystemState {name} {key} {value} {world} {error} ambient source) = Just (OInsertTag, (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)))) ->
  (forced : OrderedForcedRootBundle nameEq owner (MoreTransitions coreHead coreTail) [] (MoreTransitions (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient source)} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent))} nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) NoTransitions)) ->
  (opening : BeginStep {name} {key} {value} {world} {error} nameEq keyEq actor (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)) originalEnd) ->
  (originalFinish : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) originalEnd = Just (LFinishTag, originalFinished)) ->
  componentProgram (crossingReader (snd (typedSingletonForcedRootAcrossBegin nameEq keyEq owner actor root foreignOwner foreignRoot component ambient source coreHead coreTail coreAligned absent rootChecked forced opening))) = [] ->
  (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component ambient source (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)) originalEnd (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient source)} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent))} nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) opening **
    (crossing = snd (typedSingletonForcedRootAcrossBegin nameEq keyEq owner actor root foreignOwner foreignRoot component ambient source coreHead coreTail coreAligned absent rootChecked forced opening),
     AttachedRelease name key world error value nameEq owner (MoreTransitions coreHead coreTail) component,
     EmptyNeighborRun name key world error value nameEq keyEq root actor component ambient source (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent)) originalEnd originalFinished (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient source)} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent))} nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) opening crossing originalFinish))
typedForcedCompleteNeighbor {name} {key} {world} {error} {value} nameEq keyEq owner actor root foreignOwner foreignRoot component ambient source
  coreHead coreTail coreAligned absent rootChecked forced opening originalFinish empty =
  (snd (typedSingletonForcedRootAcrossBegin nameEq keyEq owner actor root foreignOwner foreignRoot component ambient source coreHead coreTail coreAligned absent rootChecked forced opening) **
    (Refl, fst (typedSingletonForcedRootAcrossBegin nameEq keyEq owner actor root foreignOwner foreignRoot component ambient source coreHead coreTail coreAligned absent rootChecked forced opening),
     emptyNeighborCompleteNative nameEq keyEq root actor component ambient source (Fired {before = (MkSystemState {name} {key} {value} {world} {error} ambient source)} {afterState = (MkSystemState {name} {key} {value} {world} {error} ambient (insertBinding @{nameEq} root (freshFiber component Root) source absent))} nameEq keyEq (OInsert root Root component) OInsertTag rootChecked) opening
       (snd (typedSingletonForcedRootAcrossBegin nameEq keyEq owner actor root foreignOwner foreignRoot component ambient source coreHead coreTail coreAligned absent rootChecked forced opening)) originalFinish foreignRoot empty))
