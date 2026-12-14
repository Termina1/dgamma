module DGamma.R245OriginalFinishGuard

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R245FinishBeginClassification
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original R239 family when its very last core cell is LFinish,
||| classify its original readiness check from that real pre-insert view.
||| The negative certificate rejects early Begin at the actual split cut.
public export
0 r245OriginalFinishGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) ->
  (at : SystemState name key value world error) -> (prior : Transitions (sourceCoreFirst input) at) ->
  (finish : checkedApplyAction @{nameEq} @{keyEq} (LAdvance owner) at =
    Just (LFinishTag, MkSystemState (sourceAmbient input) (sourceRegistry input))) ->
  appendTransitions prior (MoreTransitions (Fired nameEq keyEq (LAdvance owner) LFinishTag finish) NoTransitions) =
    MoreTransitions (sourceCoreHead input) (sourceCoreTail input) ->
  Either (viewContains @{nameEq} owner (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) = False,
    CheckedEarlyApplication name key world error value nameEq keyEq at (LBegin actor) LBeginTag)
    (viewContains @{nameEq} owner (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) = True,
      Not (CheckedEarlyApplication name key world error value nameEq keyEq at (LBegin actor) LBeginTag))
r245OriginalFinishGuard {name} {key} {world} {error} {value}
  protocol nameEq keyEq owner actor root component input tail premises at prior finish split =
  classify (r239OriginalBeginView nameEq keyEq owner actor root component input)
  where
    0 classify : (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component
      (sourceAmbient input) (sourceRegistry input)
      (MkSystemState (sourceAmbient input) (insertBinding @{nameEq} root (freshFiber component Root)
        (sourceRegistry input) (sourceRootAbsent input))) (sourceOpened input)
      (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input)) (sourceOpening input)) ->
      Either (viewContains @{nameEq} owner (crossingSnapshot crossing) = False,
        CheckedEarlyApplication name key world error value nameEq keyEq at (LBegin actor) LBeginTag)
        (viewContains @{nameEq} owner (crossingSnapshot crossing) = True,
          Not (CheckedEarlyApplication name key world error value nameEq keyEq at (LBegin actor) LBeginTag))
    classify crossing = r245FinishBeginClassification nameEq keyEq owner actor at
      (MkSystemState (sourceAmbient input) (sourceRegistry input)) _ finish (foreignToOwner input)
      (MkO20BeginObservation (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing)
        (crossingSnapshot crossing) (crossingOwnerBefore crossing) (crossingResolveBefore crossing) Refl)
      (alignedTraceWellFormedEnd nameEq keyEq prior
        (fst (alignedAppendSplit prior
          (MoreTransitions (Fired nameEq keyEq (LAdvance owner) LFinishTag finish) NoTransitions)
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) (sourceCoreAligned input))))
        (alignedTraceWellFormedEnd nameEq keyEq (sourceEarlier input) (sourceEarlierAligned input) (replayInitialWellFormed premises)))
