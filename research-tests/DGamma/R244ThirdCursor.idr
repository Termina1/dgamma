module DGamma.R244ThirdCursor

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
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R243ActualCrossing
import DGamma.R244ActualThirdReplay
import DGamma.R244TerminalFinite
import Decidable.Equality

%default total
%unbound_implicits off

||| Reach the actual third tape with its own bundle, retained original
||| uniqueness and the explicit appended finite derivation. No target
||| uniqueness, equivalent tape, or third step is supplied by the caller.
public export
0 r244ThirdCursor :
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
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq (r240OriginalWithTail input tail)) ->
  (cursor : O19ReachedCursor name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) **
    the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
      (cursorFinal cursor ** cursorTrace cursor) =
    (replayedFinal (terminalResult (r244ActualThirdReplay protocol nameEq keyEq owner actor root component input tail premises empty ready)) **
     swappedTrace (terminalResult (r244ActualThirdReplay protocol nameEq keyEq owner actor root component input tail premises empty ready))))
r244ThirdCursor {name} {key} {world} {error} {value} protocol nameEq keyEq owner actor root component input tail premises empty ready unique =
  consume (swappedTrace (finishResult (DPair.snd (r240SecondSwap protocol nameEq keyEq owner actor root component input tail premises empty))))
    (r242ActualThreeSegments protocol nameEq keyEq owner actor root component input tail premises empty)
    (DPair.fst (r243ActualCrossing protocol nameEq keyEq owner actor root component input tail premises empty))
    (r244ActualThirdReplay protocol nameEq keyEq owner actor root component input tail premises empty ready)
  where
    0 consume : {end : SystemState name key value world error} -> (reached : Transitions (sourceFirst input) end) ->
      (segments : R242ThreeSegments name key world error value nameEq keyEq (r239Front input) tail actor root component reached) ->
      FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) reached ->
      (node : R244TerminalSwap name key world error value protocol nameEq keyEq (sourceEarlier input)
        (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component segments) ->
      (cursor : O19ReachedCursor name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) **
        the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
          (cursorFinal cursor ** cursorTrace cursor) = (replayedFinal (terminalResult node) ** swappedTrace (terminalResult node)))
    consume reached segments beforeChain node = finish
      (o19AppendFinite beforeChain (r244TerminalFinite reached segments node))
      where
        0 finish : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
          (r240OriginalWithTail input tail) (swappedTrace (terminalResult node)) ->
          (cursor : O19ReachedCursor name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail) **
            the (end : SystemState name key value world error ** Transitions (sourceFirst input) end)
              (cursorFinal cursor ** cursorTrace cursor) = (replayedFinal (terminalResult node) ** swappedTrace (terminalResult node)))
        finish chain = (MkO19ReachedCursor (replayedFinal (terminalResult node)) (swappedTrace (terminalResult node))
          (swappedPremises (terminalResult node))
          (uniqueInsertionsAfterFiniteDerivation name key world error value protocol nameEq keyEq chain unique) chain ** Refl)
