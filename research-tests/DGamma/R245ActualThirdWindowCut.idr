module DGamma.R245ActualThirdWindowCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R242Segments
import DGamma.R242ActualSegments
import DGamma.R243ActualCrossing
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R245ActualThirdReplayForeignView
import DGamma.R245ThirdWindowCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the common cut and native suffix seal from the genuine two
||| original root swaps and the actual guarded third replay. The observed
||| view exclusion proves the early guard; no alternate target is supplied.
public export
0 r245ActualThirdWindowCut :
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
  R245ThirdWindowCut name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
    (sourceEarlier input) (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component
r245ActualThirdWindowCut protocol nameEq keyEq owner actor root component input tail premises empty excludes terminalShape =
  MkR245ThirdWindowCut
    (replayedFinal (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    (DPair.fst (r243ActualCrossing protocol nameEq keyEq owner actor root component input tail premises empty))
    (fst (snd (DPair.snd (r243ActualCrossing protocol nameEq keyEq owner actor root component input tail premises empty))))
    (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)
    (r245ActualThirdReplayForeignView protocol nameEq keyEq owner actor root component input tail premises empty excludes terminalShape)
