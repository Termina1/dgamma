module DGamma.R239RetiringReplay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R230SerialRootBegin
import DGamma.R230EmptyNeighborFinish
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R236NativeTape
import DGamma.R237SegmentedReplay
import DGamma.R237SegmentedSuccess
import DGamma.R237SegmentedIdentity
import DGamma.R237SegmentedGeometry
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239RegistryEndpoint
import DGamma.R239ActualEndpoint
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A nonempty suffix read from one real checked original ORetire. Replay
||| again takes only original commands, not the old proof's reached tape.
public export
r239ReplayRetiringSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {owner : name} -> (actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (olderNext : SystemState name key value world error) ->
  (0 originalRetire : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORetire root) (sourceFinished input) = Just (ORetireTag, olderNext)) ->
  Maybe (SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] [ORetire root])
r239ReplayRetiringSource nameEq keyEq actor root component input olderNext originalRetire =
  r237ReplaySegments nameEq keyEq (MkSystemState (sourceAmbient input) (sourceRegistry input)) (r239Front input)
    [transitionAction (beginTransition (sourceOpening input)),
     transitionAction (Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input))]
    [transitionAction (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input))]
    [transitionAction (Fired nameEq keyEq (ORetire root) ORetireTag originalRetire)]

||| All three real interpreter calls succeed on the local reference license:
||| a two-edge neighbor, a singleton root and a nonempty retirement suffix.
public export
0 r239TwoOneOneSuccess : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, cut, opened, finished, inserted, finalState : SystemState name key value world error} ->
  (front : Transitions first cut) -> (beginAct, finishAct, rootAct, retireAct : Action name key value world error) ->
  (openCheck : checkedApplyAction @{nameEq} @{keyEq} beginAct cut = Just (LBeginTag, opened)) ->
  (finishCheck : checkedApplyAction @{nameEq} @{keyEq} finishAct opened = Just (LFinishTag, finished)) ->
  (rootCheck : checkedApplyAction @{nameEq} @{keyEq} rootAct finished = Just (OInsertTag, inserted)) ->
  (retireCheck : checkedApplyAction @{nameEq} @{keyEq} retireAct inserted = Just (ORetireTag, finalState)) ->
  (out : SegmentedReplay name key world error value nameEq keyEq front [beginAct, finishAct] [rootAct] [retireAct] **
    r237ReplaySegments nameEq keyEq cut front [beginAct, finishAct] [rootAct] [retireAct] = Just out)
r239TwoOneOneSuccess nameEq keyEq front beginAct finishAct rootAct retireAct openCheck finishCheck rootCheck retireCheck =
  case r237SegmentsFromLocalReferences nameEq keyEq front [beginAct, finishAct] [rootAct] [retireAct]
    (MoreTransitions (Fired nameEq keyEq beginAct LBeginTag openCheck) (MoreTransitions (Fired nameEq keyEq finishAct LFinishTag finishCheck) NoTransitions)) (MoreTransitions (Fired nameEq keyEq rootAct OInsertTag rootCheck) NoTransitions) (MoreTransitions (Fired nameEq keyEq retireAct ORetireTag retireCheck) NoTransitions)
    (AlignedStep beginAct LBeginTag openCheck _ (AlignedStep finishAct LFinishTag finishCheck NoTransitions AlignedEnd))
    (AlignedStep rootAct OInsertTag rootCheck NoTransitions AlignedEnd)
    (AlignedStep retireAct ORetireTag retireCheck NoTransitions AlignedEnd) Refl Refl Refl of
      (out ** (computed, _, _, _)) => (out ** computed)

||| The four reference edges use the exact same dictionaries as the actual
||| three calls. Identify dependent endpoint and physical tape together.
public export
0 r239TwoOneOneIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, cut, opened, finished, inserted, finalState : SystemState name key value world error} ->
  (front : Transitions first cut) -> (beginAct, finishAct, rootAct, retireAct : Action name key value world error) ->
  (openCheck : checkedApplyAction @{nameEq} @{keyEq} beginAct cut = Just (LBeginTag, opened)) ->
  (finishCheck : checkedApplyAction @{nameEq} @{keyEq} finishAct opened = Just (LFinishTag, finished)) ->
  (rootCheck : checkedApplyAction @{nameEq} @{keyEq} rootAct finished = Just (OInsertTag, inserted)) ->
  (retireCheck : checkedApplyAction @{nameEq} @{keyEq} retireAct inserted = Just (ORetireTag, finalState)) ->
  (out : SegmentedReplay name key world error value nameEq keyEq front [beginAct, finishAct] [rootAct] [retireAct]) ->
  the (end : SystemState name key value world error ** Transitions first end)
    (finalState ** appendTransitions front (MoreTransitions (Fired nameEq keyEq beginAct LBeginTag openCheck) (MoreTransitions (Fired nameEq keyEq finishAct LFinishTag finishCheck) (MoreTransitions (Fired nameEq keyEq rootAct OInsertTag rootCheck) (MoreTransitions (Fired nameEq keyEq retireAct ORetireTag retireCheck) NoTransitions))))) =
  (alignedReplayEnd (replaySuffix out) ** reachedTape out)
r239TwoOneOneIdentity nameEq keyEq front beginAct finishAct rootAct retireAct openCheck finishCheck rootCheck retireCheck out =
  r237SegmentedAssemblyIdentity nameEq keyEq front out (MoreTransitions (Fired nameEq keyEq beginAct LBeginTag openCheck) (MoreTransitions (Fired nameEq keyEq finishAct LFinishTag finishCheck) (MoreTransitions (Fired nameEq keyEq rootAct OInsertTag rootCheck) (MoreTransitions (Fired nameEq keyEq retireAct ORetireTag retireCheck) NoTransitions))))
    (AlignedStep beginAct LBeginTag openCheck _
      (AlignedStep finishAct LFinishTag finishCheck _
        (AlignedStep rootAct OInsertTag rootCheck _
          (AlignedStep retireAct ORetireTag retireCheck NoTransitions AlignedEnd)))) Refl _ Refl

||| Derive a retirement license at the R230 root target via the actual
||| successful base evaluator and its B-checked endpoint observation.
public export
0 r239RetirementAtDerivedRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (olderNext : SystemState name key value world error) ->
  (original : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORetire root) (sourceFinished input) = Just (ORetireTag, olderNext)) ->
  (next : CheckedEarlyApplication name key world error value nameEq keyEq (earlyApplicationFinal (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) (ORetire root) ORetireTag **
    R239EndpointAgreement olderNext (earlyApplicationFinal next))
r239RetirementAtDerivedRoot nameEq keyEq owner actor root component input empty olderNext original =
  case r239ActualSourceSuccess nameEq keyEq owner actor root component input empty of
    (base ** observed) => r239RetireFromAgreement nameEq keyEq root (sourceFinished input) (earlyApplicationFinal (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) olderNext
      (replace {p = R239EndpointAgreement (sourceFinished input)}
        (sym (cong DPair.fst (r239ActualNativeIdentity nameEq keyEq owner actor root component input empty base observed)))
        (r239ActualEndpointAgreement nameEq keyEq owner actor root component input empty base observed))
      (checkedActionTargetValid nameEq keyEq (OInsert root Root component) (MkSystemState (sourceAmbient input) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceRegistry input)))
        (earlyApplicationFinal (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) OInsertTag (earlyApplicationChecked (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty)))) original

||| Actually execute the nonempty suffix read from the original ORetire.
||| Its returned state preserves the exact observable successor (not equality
||| of erased registry proof terms). No reference path enters the evaluator.
public export
0 r239ActualRetiringSourceSuccess : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (olderNext : SystemState name key value world error) ->
  (original : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORetire root) (sourceFinished input) = Just (ORetireTag, olderNext)) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] [ORetire root] **
    (r239ReplayRetiringSource nameEq keyEq actor root component input olderNext original = Just out,
     R239EndpointAgreement olderNext (alignedReplayEnd (replaySuffix out))))
r239ActualRetiringSourceSuccess nameEq keyEq owner actor root component input empty olderNext original =
  case r239RetirementAtDerivedRoot nameEq keyEq owner actor root component input empty olderNext original of
    (next ** equivalent) => case r239TwoOneOneSuccess nameEq keyEq (r239Front input) (LBegin actor) (LAdvance actor) (OInsert root Root component) (ORetire root)
        (beginEquation (crossingEarlyOpening (r239OriginalBeginView nameEq keyEq owner actor root component input))) (completedFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))
        (earlyApplicationChecked (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) (earlyApplicationChecked next) of
      (out ** computed) => (out ** (computed,
        replace {p = R239EndpointAgreement olderNext}
          (cong DPair.fst (r239TwoOneOneIdentity nameEq keyEq (r239Front input) (LBegin actor) (LAdvance actor) (OInsert root Root component) (ORetire root)
        (beginEquation (crossingEarlyOpening (r239OriginalBeginView nameEq keyEq owner actor root component input))) (completedFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))
        (earlyApplicationChecked (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) (earlyApplicationChecked next) out)) equivalent))

||| The fourth returned native cell is really after the two-edge neighbor
||| and the singleton root. This is measured on the computed global tape.
public export
0 r239RetiringSuffixReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (olderNext : SystemState name key value world error) ->
  (original : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
    (ORetire root) (sourceFinished input) = Just (ORetireTag, olderNext)) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] [ORetire root]) ->
  (0 computed : r239ReplayRetiringSource nameEq keyEq actor root component input olderNext original = Just out) ->
  (r236DropNative ((transitionCount (r239Front input) + 2) + 1) (reachedTape out) =
      (alignedReplayEnd (replayLeft out) ** alignedReplayTrace (replaySuffix out)),
   transitionCount (alignedReplayTrace (replaySuffix out)) = 1,
   macroNativeWord (alignedReplayTrace (replaySuffix out)) = [ORetire root])
r239RetiringSuffixReadback nameEq keyEq owner actor root component input empty olderNext original out computed =
  (r237SuffixLocatedSlice (r239Front input) out,
   Builtin.snd (Builtin.snd (r237SegmentWidths out)), alignedReplayExactWord (replaySuffix out))
