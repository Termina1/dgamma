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
