module DGamma.R239PhysicalTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R230SerialRootBegin
import DGamma.R230EmptyNeighborFinish
import DGamma.R222SerialReplayR214
import DGamma.R236NativeTape
import DGamma.R237SegmentedReplay
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R239ActualEndpoint
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact typed occurrence on a real dependent tape, with measured slot and
||| actual rule tag. Equal raw words alone cannot construct this witness.
public export
record R239MeasuredSite
  {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (action : Action name key value world error) (tag : RuleTag) (ordinal : Nat)
  (tape : Transitions first last) where
  constructor MkR239MeasuredSite
  actualOccurrence : LocatedActionOccurrence action tape
  0 actualOrdinal : locatedActionOrdinal actualOccurrence = ordinal
  0 actualRule : transitionTag (locatedTransition actualOccurrence) = tag

||| Locate an actual native edge by its split and measured prefix.
public export
0 r239MeasureSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, afterState, last : SystemState name key value world error} ->
  (frontPart : Transitions first before) -> (edge : Transition before afterState) ->
  (suffix : Transitions afterState last) -> (whole : Transitions first last) ->
  appendTransitions frontPart (MoreTransitions edge suffix) = whole ->
  (ordinal : Nat) -> transitionCount frontPart = ordinal ->
  R239MeasuredSite (transitionAction edge) (transitionTag edge) ordinal whole
r239MeasureSite {before} {afterState} frontPart edge suffix whole split ordinal measured =
  MkR239MeasuredSite (MkLocatedActionOccurrence before afterState frontPart edge suffix Refl split) measured Refl

||| All original action/tag sites at k, k+1, k+2 on the literal source tape.
public export
0 r239OriginalSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (R239MeasuredSite (OInsert root Root component) OInsertTag (transitionCount (r239Front input) + 0) (r239Original nameEq keyEq actor root component input),
   R239MeasuredSite (LBegin actor) LBeginTag (transitionCount (r239Front input) + 1) (r239Original nameEq keyEq actor root component input),
   R239MeasuredSite (LAdvance actor) LFinishTag (transitionCount (r239Front input) + 2) (r239Original nameEq keyEq actor root component input))
r239OriginalSites {name} {key} {world} {error} {value} nameEq keyEq owner actor root component input = (slotted0, slotted1, slotted2)
  where
    0 firstEdge : Transition (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (sourceRegistry input)) (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (insertBinding @{nameEq} root (freshFiber component Root) (sourceRegistry input) (sourceRootAbsent input)))
    firstEdge = Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input)
    0 secondEdge : Transition (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (insertBinding @{nameEq} root (freshFiber component Root) (sourceRegistry input) (sourceRootAbsent input))) (sourceOpened input)
    secondEdge = beginTransition (sourceOpening input)
    0 thirdEdge : Transition (sourceOpened input) (sourceFinished input)
    thirdEdge = Fired nameEq keyEq (LAdvance actor) LFinishTag (sourceFinish input)
    0 slotted0 : R239MeasuredSite (transitionAction firstEdge) (transitionTag firstEdge) (transitionCount (r239Front input) + 0)
      (appendTransitions (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions))))
    slotted0 = r239MeasureSite (r239Front input) firstEdge (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions)) _ Refl _ (sym (plusZeroRightNeutral (transitionCount (r239Front input))))
    0 slotted1 : R239MeasuredSite (transitionAction secondEdge) (transitionTag secondEdge) (transitionCount (r239Front input) + 1)
      (appendTransitions (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions))))
    slotted1 = r239MeasureSite (appendTransitions (r239Front input) (MoreTransitions firstEdge NoTransitions)) secondEdge (MoreTransitions thirdEdge NoTransitions) _
      (appendTransitionsAssociative (r239Front input) (MoreTransitions firstEdge NoTransitions) (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions))) _
      (r236NativeAppendCount (r239Front input) (MoreTransitions firstEdge NoTransitions))
    0 slotted2 : R239MeasuredSite (transitionAction thirdEdge) (transitionTag thirdEdge) (transitionCount (r239Front input) + 2)
      (appendTransitions (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions))))
    slotted2 = r239MeasureSite (appendTransitions (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge NoTransitions))) thirdEdge NoTransitions _
      (appendTransitionsAssociative (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge NoTransitions)) (MoreTransitions thirdEdge NoTransitions)) _
      (r236NativeAppendCount (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge NoTransitions)))

||| Complete returned positions on the actual interpreter output, including
||| the exact root instance at k+2, not another same-name occurrence.
public export
0 r239ReturnedSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] []) ->
  (0 computed : r239ReplaySourceTail nameEq keyEq actor root component input = Just out) ->
  (R239MeasuredSite (OInsert root Root component) OInsertTag (transitionCount (r239Front input) + 2) (reachedTape out),
   R239MeasuredSite (LBegin actor) LBeginTag (transitionCount (r239Front input) + 0) (reachedTape out),
   R239MeasuredSite (LAdvance actor) LFinishTag (transitionCount (r239Front input) + 1) (reachedTape out))
r239ReturnedSites {name} {key} {world} {error} {value} nameEq keyEq owner actor root component input empty out computed =
  replace {p = \pair => (R239MeasuredSite (OInsert root Root component) OInsertTag (transitionCount (r239Front input) + 2) (DPair.snd pair),
      R239MeasuredSite (LBegin actor) LBeginTag (transitionCount (r239Front input) + 0) (DPair.snd pair),
      R239MeasuredSite (LAdvance actor) LFinishTag (transitionCount (r239Front input) + 1) (DPair.snd pair))}
    (r239ActualNativeIdentity nameEq keyEq owner actor root component input empty out computed) (slotted2, slotted0, slotted1)
  where
    0 firstEdge : Transition (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (sourceRegistry input)) (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (neighborOpenRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceRegistry input)))
    firstEdge = beginTransition (crossingEarlyOpening (r239OriginalBeginView nameEq keyEq owner actor root component input))
    0 secondEdge : Transition (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (neighborOpenRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceRegistry input))) (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceRegistry input)))
    secondEdge = Fired nameEq keyEq (LAdvance actor) LFinishTag (completedFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))
    0 thirdEdge : Transition (MkSystemState {name} {key} {value} {world} {error} (sourceAmbient input) (neighborFinishRegistry nameEq actor (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderParent (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingReaderTable (r239OriginalBeginView nameEq keyEq owner actor root component input)) (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) (sourceRegistry input))) (earlyApplicationFinal (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty)))
    thirdEdge = framedRootNativeEdge nameEq keyEq root component (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))
    0 slotted0 : R239MeasuredSite (transitionAction firstEdge) (transitionTag firstEdge) (transitionCount (r239Front input) + 0)
      (appendTransitions (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions))))
    slotted0 = r239MeasureSite (r239Front input) firstEdge (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions)) _ Refl _ (sym (plusZeroRightNeutral (transitionCount (r239Front input))))
    0 slotted1 : R239MeasuredSite (transitionAction secondEdge) (transitionTag secondEdge) (transitionCount (r239Front input) + 1)
      (appendTransitions (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions))))
    slotted1 = r239MeasureSite (appendTransitions (r239Front input) (MoreTransitions firstEdge NoTransitions)) secondEdge (MoreTransitions thirdEdge NoTransitions) _
      (appendTransitionsAssociative (r239Front input) (MoreTransitions firstEdge NoTransitions) (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions))) _
      (r236NativeAppendCount (r239Front input) (MoreTransitions firstEdge NoTransitions))
    0 slotted2 : R239MeasuredSite (transitionAction thirdEdge) (transitionTag thirdEdge) (transitionCount (r239Front input) + 2)
      (appendTransitions (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge (MoreTransitions thirdEdge NoTransitions))))
    slotted2 = r239MeasureSite (appendTransitions (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge NoTransitions))) thirdEdge NoTransitions _
      (appendTransitionsAssociative (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge NoTransitions)) (MoreTransitions thirdEdge NoTransitions)) _
      (r236NativeAppendCount (r239Front input) (MoreTransitions firstEdge (MoreTransitions secondEdge NoTransitions)))

||| A paired roster of typed sites in both directions. Each row has an
||| actual source and returned occurrence of the same full action and tag;
||| the measured ordinal cycles k→k+2, k+1→k, k+2→k+1 (and vice versa).
public export
0 r239PairedSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] []) ->
  (0 computed : r239ReplaySourceTail nameEq keyEq actor root component input = Just out) ->
  ((R239MeasuredSite (OInsert root Root component) OInsertTag (transitionCount (r239Front input) + 0) (r239Original nameEq keyEq actor root component input), R239MeasuredSite (OInsert root Root component) OInsertTag (transitionCount (r239Front input) + 2) (reachedTape out)),
   (R239MeasuredSite (LBegin actor) LBeginTag (transitionCount (r239Front input) + 1) (r239Original nameEq keyEq actor root component input), R239MeasuredSite (LBegin actor) LBeginTag (transitionCount (r239Front input) + 0) (reachedTape out)),
   (R239MeasuredSite (LAdvance actor) LFinishTag (transitionCount (r239Front input) + 2) (r239Original nameEq keyEq actor root component input), R239MeasuredSite (LAdvance actor) LFinishTag (transitionCount (r239Front input) + 1) (reachedTape out)))
r239PairedSites nameEq keyEq owner actor root component input empty out computed =
  case r239OriginalSites nameEq keyEq owner actor root component input of
    (oldRoot, oldBegin, oldFinish) => case r239ReturnedSites nameEq keyEq owner actor root component input empty out computed of
      (newRoot, newBegin, newFinish) => ((oldRoot, newRoot), (oldBegin, newBegin), (oldFinish, newFinish))
