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

||| Compare the actual original and replay-created endpoints: derive both
||| rows from the checked edges, then commute the physical root head past
||| the two neighbor replacements. Nothing assumes endpoint isomorphism.
public export
0 r239ActualEndpointAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] []) ->
  (0 computed : r239ReplaySourceTail nameEq keyEq actor root component input = Just out) ->
  R239EndpointAgreement (sourceFinished input) (alignedReplayEnd (replaySuffix out))
r239ActualEndpointAgreement {name} {key} {world} {error} {value} nameEq keyEq owner actor root component input empty out computed =
  replace {p = R239EndpointAgreement (sourceFinished input)}
    (cong DPair.fst (r239ActualNativeIdentity nameEq keyEq owner actor root component input empty out computed))
    (replace {p = \at => R239EndpointAgreement at (earlyApplicationFinal (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty)))}
      (sym (r239OriginalFinishExact nameEq keyEq owner actor root component input empty))
      (readInsertion (earlyApplicationFinal (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) (foreignInsertPlanView nameEq keyEq root Root component (sourceAmbient input) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceRegistry input))
        OInsertTag (earlyApplicationFinal (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty)))
        (checkedActionProjects nameEq keyEq (OInsert root Root component) (MkSystemState (sourceAmbient input) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceRegistry input)))
          (earlyApplicationFinal (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) OInsertTag (earlyApplicationChecked (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty)))))))
  where
    0 readInsertion : (target : SystemState name key value world error) ->
      ForeignInsertPlanView name key world error value nameEq keyEq root Root component (sourceAmbient input) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceRegistry input)) OInsertTag target ->
      R239EndpointAgreement (MkSystemState (sourceAmbient input) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (insertBinding @{nameEq} root (freshFiber component Root) (sourceRegistry input) (sourceRootAbsent input)))) target
    readInsertion _ (MkForeignInsertPlanView absent _) = MkR239EndpointAgreement Refl
      (trans (r239FinishInsertBindings nameEq actor root (foreignToRoot input) component (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input))
        (sourceRegistry input) (sourceRootAbsent input))
        (sym (insertBindingRuntimeBindings nameEq root (freshFiber component Root) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceRegistry input)) absent)))

||| Read one checked original ORetire, reproduce the same lookup on the
||| other side, then run preservation on the new raw update to seal a real
||| checked edge and the exact updated ordered state relation.
public export
0 r239RetireFromAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) ->
  (left, right, retiredLeft : SystemState name key value world error) -> R239EndpointAgreement left right ->
  registryWellFormed @{nameEq} @{keyEq} right = True ->
  checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (ORetire root) left = Just (ORetireTag, retiredLeft) ->
  (next : CheckedEarlyApplication name key world error value nameEq keyEq right (ORetire root) ORetireTag **
    R239EndpointAgreement retiredLeft (earlyApplicationFinal next))
r239RetireFromAgreement {name} {key} {world} {error} {value} nameEq keyEq root
  (MkSystemState wl rl) (MkSystemState wr rr) retiredLeft agrees wf original =
  case retireSuccessView nameEq keyEq root wl rl ORetireTag retiredLeft
    (checkedActionProjects nameEq keyEq (ORetire root) (MkSystemState wl rl) retiredLeft ORetireTag original) of
    MkRetireSuccessView oldFiber found => seal oldFiber (trans (sym (r239AgreementLookup nameEq root agrees)) found)
  where
    0 seal : (oldFiber : Fiber name key value world error) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} root rr = Just oldFiber ->
      (next : CheckedEarlyApplication name key world error value nameEq keyEq (MkSystemState wr rr) (ORetire root) ORetireTag **
        R239EndpointAgreement (MkSystemState wl (replaceBinding @{nameEq} root (retireFiber oldFiber) rl)) (earlyApplicationFinal next))
    seal oldFiber found =
      (MkCheckedEarlyApplication (MkSystemState wr (replaceBinding @{nameEq} root (retireFiber oldFiber) rr))
        (checkRawAtExactEndpoint nameEq keyEq (ORetire root) ORetireTag (MkSystemState wr rr) _ wf (rewrite found in Refl)) **
       MkR239EndpointAgreement (sameAmbient agrees)
         (trans (replaceBindingRuntimeBindings nameEq root (retireFiber oldFiber) rl)
           (trans (cong (replaceEntries @{nameEq} root (retireFiber oldFiber)) (sameOrderedRows agrees))
             (sym (replaceBindingRuntimeBindings nameEq root (retireFiber oldFiber) rr)))))
