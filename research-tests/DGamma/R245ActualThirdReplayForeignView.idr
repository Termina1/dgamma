module DGamma.R245ActualThirdReplayForeignView

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R242Segments
import DGamma.R242ActualSegments
import DGamma.R244TerminalSwap
import DGamma.R244ActualThirdReplay
import DGamma.R245GuardAtOriginalCell
import Decidable.Equality

%default total
%unbound_implicits off

||| Replay the same third frozen node with the earlier checked Begin derived
||| at its authentic original terminal cut. The original owner-edge shape and
||| exclusion in the actually resolved pre-insert view remain explicit.
public export
0 r245ActualThirdReplayForeignView :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (0 excludes : viewContains @{nameEq} owner (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) = False) ->
  (0 terminalShape : {at : SystemState name key value world error} ->
    (prior : Transitions (sourceCoreFirst input) at) ->
    (edge : Transition at (MkSystemState (sourceAmbient input) (sourceRegistry input))) ->
    appendTransitions prior (MoreTransitions edge NoTransitions) = MoreTransitions (sourceCoreHead input) (sourceCoreTail input) ->
    (PaperActivationStep edge, transitionActor edge = owner)) ->
  R244TerminalSwap name key world error value protocol nameEq keyEq (sourceEarlier input)
    (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component
    (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)
r245ActualThirdReplayForeignView {name} {key} {world} {error} {value}
  protocol nameEq keyEq owner actor root component input tail premises empty excludes terminalShape =
  r244ActualThirdReplay protocol nameEq keyEq owner actor root component input tail premises empty
    (ready (r239OriginalBeginView nameEq keyEq owner actor root component input) excludes)
  where
    0 ready : (crossing : SerialRootBeginCrossing name key world error value nameEq keyEq root actor component
      (sourceAmbient input) (sourceRegistry input)
      (MkSystemState (sourceAmbient input) (insertBinding @{nameEq} root (freshFiber component Root)
        (sourceRegistry input) (sourceRootAbsent input))) (sourceOpened input)
      (Fired nameEq keyEq (OInsert root Root component) OInsertTag (sourceRootChecked input)) (sourceOpening input)) ->
      viewContains @{nameEq} owner (crossingSnapshot crossing) = False ->
      {at : SystemState name key value world error} ->
      (prior : Transitions (sourceCoreFirst input) at) ->
      (edge : Transition at (MkSystemState (sourceAmbient input) (sourceRegistry input))) ->
      (split : appendTransitions prior (MoreTransitions edge NoTransitions) = MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) ->
      (PaperActivationStep edge, transitionActor edge = owner,
        (early : SystemState name key value world error **
          checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) at = Just (LBeginTag, early)))
    ready crossing excluded {at} prior edge split =
      r245GuardAtOriginalCell nameEq keyEq owner actor at (MkSystemState (sourceAmbient input) (sourceRegistry input)) _ edge
        (snd alignment) (fst (terminalShape prior edge split)) (snd (terminalShape prior edge split)) (foreignToOwner input)
        (MkO20BeginObservation (crossingReader crossing) (crossingReaderParent crossing) (crossingReaderTable crossing)
          (crossingSnapshot crossing) (crossingOwnerBefore crossing) (crossingResolveBefore crossing) Refl)
        (alignedTraceWellFormedEnd nameEq keyEq prior (fst alignment)
          (alignedTraceWellFormedEnd nameEq keyEq (sourceEarlier input) (sourceEarlierAligned input) (replayInitialWellFormed premises)))
        excluded
      where
        0 alignment : (AlignedTransitions name key world error value nameEq keyEq prior,
          AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge NoTransitions))
        alignment = alignedAppendSplit prior (MoreTransitions edge NoTransitions)
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) (sourceCoreAligned input))
