module DGamma.R239ReturnedTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R227AttachedRootFrame
import DGamma.R230SerialRootBegin
import DGamma.R230TypedFreshBegin
import DGamma.R230EmptyNeighborFinish
import DGamma.R230EmptyNeighborWindow
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R236NativeTape
import DGamma.R237SegmentedReplay
import DGamma.R237SegmentedGeometry
import DGamma.R239NeutralTail
import DGamma.R239SourceTail
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Observe the old Begin on the original checked tail. It is not a user
||| supplied reader, and its program is the only emptiness test below.
public export
0 r239OriginalBeginView : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  SerialRootBeginCrossing name key world error value nameEq keyEq root actor component
    (sourceAmbient input) (sourceRegistry input)
    (MkSystemState (sourceAmbient input) (insertBinding @{nameEq} root (freshFiber component Root)
      (sourceRegistry input) (sourceRootAbsent input))) (sourceOpened input)
    (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input)) (sourceOpening input)
r239OriginalBeginView nameEq keyEq owner actor root component input =
  Builtin.snd (typedSingletonForcedRootAcrossBegin nameEq keyEq owner actor root
    (foreignToOwner input) (foreignToRoot input) component (sourceAmbient input) (sourceRegistry input)
    (sourceCoreHead input) (sourceCoreTail input) (sourceCoreAligned input) (sourceRootAbsent input)
    (sourceRootChecked input) (sourceForced input) (sourceOpening input))

||| Derive the three alternative native cells from the original forced
||| singleton and the observed original empty reader, not from replay.
public export
0 r239LicenseFromSource : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = [] ->
  EmptyNeighborRun name key world error value nameEq keyEq root actor component
    (sourceAmbient input) (sourceRegistry input)
    (MkSystemState (sourceAmbient input) (insertBinding @{nameEq} root (freshFiber component Root)
      (sourceRegistry input) (sourceRootAbsent input))) (sourceOpened input) (sourceFinished input)
    (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input)) (sourceOpening input)
    (r239OriginalBeginView nameEq keyEq owner actor root component input) (sourceFinish input)
r239LicenseFromSource nameEq keyEq owner actor root component input empty =
  emptyNeighborCompleteNative nameEq keyEq root actor component (sourceAmbient input) (sourceRegistry input)
    (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input))
    (sourceOpening input) (r239OriginalBeginView nameEq keyEq owner actor root component input)
    (sourceFinish input) (foreignToRoot input) empty

||| Actual successful replay at arbitrary retained original frame. Empty
||| means the reader observed at the original Begin has an empty program.
public export
0 r239ActualSourceSuccess : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = [] ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] [] **
    r239ReplaySourceTail nameEq keyEq actor root component input = Just out)
r239ActualSourceSuccess nameEq keyEq owner actor root component input empty =
  case r239TwoThenOneSuccess nameEq keyEq (r239Front input) (LBegin actor) (LAdvance actor) (OInsert root Root component)
    (beginEquation (crossingEarlyOpening (r239OriginalBeginView nameEq keyEq owner actor root component input)))
    (completedFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))
    (earlyApplicationChecked (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) of
      (out ** (computed, _, _)) => (out ** computed)

||| Identify the whole actual dependent tape with the derived license's cells.
||| Both paths explicitly carry the same checker dictionaries.
public export
0 r239ActualNativeIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] []) ->
  (0 computed : r239ReplaySourceTail nameEq keyEq actor root component input = Just out) ->
  the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
    ((earlyApplicationFinal (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) ** appendTransitions (r239Front input) (MoreTransitions (beginTransition (crossingEarlyOpening (r239OriginalBeginView nameEq keyEq owner actor root component input)))
      (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag (completedFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty)))
        (MoreTransitions (framedRootNativeEdge nameEq keyEq root component (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) NoTransitions)))) =
  (alignedReplayEnd (replaySuffix out) ** reachedTape out)
r239ActualNativeIdentity nameEq keyEq owner actor root component input empty out computed =
  r239TwoThenOneIdentity nameEq keyEq (r239Front input) (beginEquation (crossingEarlyOpening (r239OriginalBeginView nameEq keyEq owner actor root component input)))
    (completedFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty)) (earlyApplicationChecked (movedRootAfterFinish (r239LicenseFromSource nameEq keyEq owner actor root component input empty))) out

||| Physically read both returned segments at absolute positions relative to
||| the real original frame. These reads use the actual global output tape.
public export
0 r239ActualCutReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] []) ->
  (0 computed : r239ReplaySourceTail nameEq keyEq actor root component input = Just out) ->
  (r236ReadNativeSlice (transitionCount (r239Front input)) 2 (reachedTape out) =
    (MkSystemState (sourceAmbient input) (sourceRegistry input) ** alignedReplayEnd (replayRight out) ** alignedReplayTrace (replayRight out)),
   r236ReadNativeSlice (transitionCount (r239Front input) + 2) 1 (reachedTape out) =
    (alignedReplayEnd (replayRight out) ** alignedReplayEnd (replayLeft out) ** alignedReplayTrace (replayLeft out)))
r239ActualCutReadback nameEq keyEq owner actor root component input empty out computed =
  (r237RightLocatedSlice (r239Front input) out, r237LeftLocatedSlice (r239Front input) out)

||| Actual final active actor. Transfer only along the proved literal
||| dependent endpoint identity, not along a lookup graph relation.
public export
0 r239ActualNeighborActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] []) ->
  (0 computed : r239ReplaySourceTail nameEq keyEq actor root component input = Just out) ->
  supportedActiveAt @{nameEq} actor (alignedReplayEnd (replaySuffix out)) = True
r239ActualNeighborActive nameEq keyEq owner actor root component input empty out computed =
  replace {p = \end => supportedActiveAt @{nameEq} actor end = True}
    (cong DPair.fst (r239ActualNativeIdentity nameEq keyEq owner actor root component input empty out computed))
    (completedNeighborActiveAtFinal (r239LicenseFromSource nameEq keyEq owner actor root component input empty))

||| Literal external order on the actual source and returned global paths.
||| The common frame is not assumed to be external-free.
public export
0 r239ActualExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, actor, root : name) ->
  (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (out : SegmentedReplay name key world error value nameEq keyEq (r239Front input)
    [LBegin actor, LAdvance actor] [OInsert root Root component] []) ->
  (0 computed : r239ReplaySourceTail nameEq keyEq actor root component input = Just out) ->
  SameExternalOrchestration nameEq (r239Original nameEq keyEq actor root component input) (reachedTape out)
r239ActualExternal {name} {key} {world} {error} {value} nameEq keyEq owner actor root component input empty out computed =
  replace {p = \pair => SameExternalOrchestration nameEq
    (r239Original nameEq keyEq actor root component input) (DPair.snd pair)}
    (r239ActualNativeIdentity nameEq keyEq owner actor root component input empty out computed)
    (join (sameExternalOrchestrationReflexiveSpike nameEq (r239Front input))
      (emptyNeighborExternal nameEq keyEq root actor component (sourceAmbient input) (sourceRegistry input)
        (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input))
        (sourceOpening input) (r239OriginalBeginView nameEq keyEq owner actor root component input) (sourceFinish input) (r239LicenseFromSource nameEq keyEq owner actor root component input empty) Refl))
  where
    0 join : {lf, lm, le, rf, rm, re : SystemState name key value world error} ->
      {lp : Transitions lf lm} -> {ls : Transitions lm le} ->
      {rp : Transitions rf rm} -> {rs : Transitions rm re} ->
      SameExternalOrchestration nameEq lp rp -> SameExternalOrchestration nameEq ls rs ->
      SameExternalOrchestration nameEq (appendTransitions lp ls) (appendTransitions rp rs)
    join SameExternalOrchestrationEnd suffix = suffix
    join {ls} (SkipLeftInternal edge rest internal tail) suffix =
      SkipLeftInternal edge (appendTransitions rest ls) internal (join tail suffix)
    join {rs} (SkipRightInternal edge rest internal tail) suffix =
      SkipRightInternal edge (appendTransitions rest rs) internal (join tail suffix)
    join {ls} {rs} (MatchExternalInput action l ll lr r rl rr la ra tail) suffix =
      MatchExternalInput action l (appendTransitions ll ls) lr r (appendTransitions rl rs) rr la ra (join tail suffix)
