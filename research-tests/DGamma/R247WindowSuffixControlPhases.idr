module DGamma.R247WindowSuffixControlPhases

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R222SerialCheckedReplay
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalFinite
import DGamma.R244TerminalSwap
import DGamma.R244ThirdSuffixWord
import DGamma.R245ReplayCutFactorization
import DGamma.R245ThirdWindowCut
import DGamma.R245ThirdWindowOperational
import DGamma.R246ControlBirthReadback
import DGamma.R246ReachedContinuation
import DGamma.R246ThirdContinuation
import DGamma.R246WindowSuffixControl
import DGamma.R247BilateralControlPhases
import DGamma.R247ControlPhase
import Decidable.Equality

%default total
%unbound_implicits off

||| Native phase, birth readback and measured global offset for a control
||| selected on the exact returned continuation. Each cut's guard is read
||| from its own checked edge; neither follows from the source attachment.
public export
0 r247WindowSuffixControlPhases :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, coreStart, cut, oldTailStart, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq source earlier core originalTail actor root component) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (controlled : name) -> {action : Action name key value world error} -> (control : O19LocalControl controlled action) ->
  (local : LocatedActionOccurrence action (continuationTape (r246ThirdContinuation (windowSecondSegments window) (windowThirdNode window)))) ->
  (hit : LocatedActionOccurrence action (swappedTrace (terminalResult (windowThirdNode window))) **
    readback : R246ControlBirthReadback name key world error value nameEq
      (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window))) controlled hit **
    (locatedActionOrdinal hit = S (S (S (transitionCount (appendTransitions earlier core)))) + locatedActionOrdinal local,
     transitionTag (locatedTransition hit) = transitionTag (locatedTransition local),
     R247ControlPhase nameEq control (actionBeforeState hit) (actionAfterState hit) (transitionTag (locatedTransition hit)) (controlNewRow readback)))
r247WindowSuffixControlPhases protocol nameEq keyEq window bundle unique controlled control local =
  case r246WindowSuffixControl protocol nameEq keyEq window bundle unique controlled control local of
    (hit ** (coordinate, tag, observed)) =>
      (hit ** observed ** (coordinate, tag,
        snd (r247BilateralControlPhases nameEq keyEq
          (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window)))
          (replayAligned bundle) (replayAligned (swappedPremises (terminalResult (windowThirdNode window))))
          controlled control hit observed)))
