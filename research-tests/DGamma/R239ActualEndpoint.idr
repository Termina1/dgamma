module DGamma.R239ActualEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R228RootRemoveAlgebra
import DGamma.R230EmptyNeighborFinish
import DGamma.R230SerialRootBegin
import DGamma.R222SerialReplayR214
import DGamma.R237SegmentedReplay
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239RegistryEndpoint
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the exact original Finish endpoint from its checked observation.
||| The onset and empty program come from the original reader observation.
public export
0 r239OriginalFinishExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  sourceFinished input = MkSystemState (sourceAmbient input) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (insertBinding @{nameEq} root (freshFiber component Root) (sourceRegistry input) (sourceRootAbsent input)))
r239OriginalFinishExact {name} {key} {world} {error} {value} nameEq keyEq owner actor root component input empty =
  observe (sourceOpened input) (crossingOnsetOriginal (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceOpening input) (sourceFinish input)
  where
    0 observe : (at : SystemState name key value world error) -> MkSystemState (sourceAmbient input) (neighborOpenRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (insertBinding @{nameEq} root (freshFiber component Root) (sourceRegistry input) (sourceRootAbsent input))) = at ->
      BeginStep nameEq keyEq actor (MkSystemState (sourceAmbient input) (insertBinding @{nameEq} root (freshFiber component Root) (sourceRegistry input) (sourceRootAbsent input))) at ->
      checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (LAdvance actor) at = Just (LFinishTag, sourceFinished input) ->
      sourceFinished input = MkSystemState (sourceAmbient input) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (insertBinding @{nameEq} root (freshFiber component Root) (sourceRegistry input) (sourceRootAbsent input)))
    observe _ Refl opening observedFinish = cong Builtin.snd (justInjective (trans (sym observedFinish)
      (finishAfterObservedSnapshot nameEq keyEq actor (sourceAmbient input) (insertBinding @{nameEq} root (freshFiber component Root) (sourceRegistry input) (sourceRootAbsent input)) (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input))
        empty (crossingOwnerInserted (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingResolveInserted (r239OriginalBeginView nameEq keyEq owner actor root component input)) opening)))
