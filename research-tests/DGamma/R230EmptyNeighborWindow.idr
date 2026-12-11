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
