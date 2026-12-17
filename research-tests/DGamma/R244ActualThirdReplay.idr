module DGamma.R244ActualThirdReplay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R242Segments
import DGamma.R242ActualSegments
import DGamma.R243OwnerBoundary
import DGamma.R243LocateOwnerBoundary
import DGamma.R243OwnerActivationDiamond
import DGamma.R244ReplayAtOwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R243ActualOwnerAABoundary
import Decidable.Equality

%default total
%unbound_implicits off

||| Real third frozen replay after the two R240 swaps. Observe the C06
||| package, then replay its exact terminal/Begin boundary and full suffix.
public export
0 r244ActualThirdReplay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (0 ready : {at : SystemState name key value world error} ->
    (prior : Transitions (sourceCoreFirst input) at) ->
    (edge : Transition at (MkSystemState (sourceAmbient input) (sourceRegistry input))) ->
    appendTransitions prior (MoreTransitions edge NoTransitions) = MoreTransitions (sourceCoreHead input) (sourceCoreTail input) ->
    (PaperActivationStep edge, transitionActor edge = owner,
     (early : SystemState name key value world error **
       checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) at = Just (LBeginTag, early)))) ->
  R244TerminalSwap name key world error value protocol nameEq keyEq (sourceEarlier input)
    (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component
    (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)
r244ActualThirdReplay {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty ready =
  produce (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)
    (swappedPremises (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    (r243ActualOwnerAABoundary protocol nameEq keyEq owner actor root component input tail premises empty ready)
  where
    0 produce : {reachedEnd : SystemState name key value world error} -> {reached : Transitions (sourceFirst input) reachedEnd} ->
      (segments : R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component reached) ->
      ReplayInvariantBundle name key world error value protocol nameEq keyEq reached ->
      (boundary : R243OwnerBoundary name key world error value nameEq keyEq (sourceEarlier input)
        (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component segments **
       LocalRelationalDiamond name key world error value nameEq keyEq (ownerTerminal boundary) (segmentOpening segments)) ->
      R244TerminalSwap name key world error value protocol nameEq keyEq (sourceEarlier input)
        (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component segments
    produce {reached} segments bundle (boundary ** diamond) =
      close (Builtin.fst (ready (ownerBeforeLast boundary) (ownerTerminal boundary) (ownerTerminalSplit boundary)))
      where
        0 close : PaperActivationStep (ownerTerminal boundary) ->
          R244TerminalSwap name key world error value protocol nameEq keyEq (sourceEarlier input)
            (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component segments
        close paper = MkR244TerminalSwap boundary paper diamond
          (r244ReplayAtOwnerBoundary protocol nameEq keyEq (sourceEarlier input) reached segments boundary bundle paper diamond)
