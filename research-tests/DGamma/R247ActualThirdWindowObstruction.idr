module DGamma.R247ActualThirdWindowObstruction

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R245ActualThirdWindowCut
import DGamma.R245ThirdWindowCut
import DGamma.R247ThirdWindowNoNeighborBlock
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the obstruction on the actual guarded R245 replay. Original
||| foreignness and the authenticated terminal split supply different
||| owners; no proposed whole target or fourth replay is an argument.
public export
0 r247ActualThirdWindowObstruction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {end : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) end) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (0 excludes : viewContains @{nameEq} owner (crossingSnapshot (r239OriginalBeginView nameEq keyEq owner actor root component input)) = False) ->
  (0 terminalShape : {at : SystemState name key value world error} ->
    (prior : Transitions (sourceCoreFirst input) at) ->
    (edge : Transition at (MkSystemState (sourceAmbient input) (sourceRegistry input))) ->
    appendTransitions prior (MoreTransitions edge NoTransitions) = MoreTransitions (sourceCoreHead input) (sourceCoreTail input) ->
    (PaperActivationStep edge, transitionActor edge = owner)) ->
  (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
    (sourceEarlier input) (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component **
    Not (LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (swappedTrace (terminalResult (windowThirdNode window)))))
r247ActualThirdWindowObstruction {name} {key} {world} {error} {value}
    protocol nameEq keyEq owner actor root component input tail bundle empty excludes terminalShape =
  consume (r245ActualThirdWindowCut protocol nameEq keyEq owner actor root component input tail bundle empty excludes terminalShape)
  where
    0 consume : (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
      (sourceEarlier input) (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component) ->
      (observed : R245ThirdWindowCut name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)
        (sourceEarlier input) (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) tail actor root component **
        Not (LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (swappedTrace (terminalResult (windowThirdNode observed)))))
    consume window = (window ** r247ThirdWindowNoNeighborBlock (windowSecondTape window) (windowSecondSegments window)
      (windowThirdNode window) (snd (terminalShape (ownerBeforeLast (terminalBoundary (windowThirdNode window)))
        (ownerTerminal (terminalBoundary (windowThirdNode window))) (ownerTerminalSplit (terminalBoundary (windowThirdNode window)))))
      (foreignToOwner input))
