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
