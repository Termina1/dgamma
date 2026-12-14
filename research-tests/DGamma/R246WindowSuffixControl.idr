module DGamma.R246WindowSuffixControl

import DGamma.Calculus
import DGamma.Coeffects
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
import DGamma.R246ContinuationLocation
import DGamma.R246ControlBirthReadback
import DGamma.R246ReachedContinuation
import DGamma.R246ThirdContinuation
import DGamma.R246WindowLinkedControl
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back a native control selected inside the actual third continuation.
||| Its position is measured from the reached cut. On that exact occurrence
||| prove immutable row metadata and bilateral birth readback; no control
||| is invented when the actual continuation has none.
public export
0 r246WindowSuffixControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, sourceEnd, coreStart, cut, oldTailStart, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq source earlier core originalTail actor root component) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (controlled : name) -> {action : Action name key value world error} -> O19LocalControl controlled action ->
  (local : LocatedActionOccurrence action (continuationTape (r246ThirdContinuation (windowSecondSegments window) (windowThirdNode window)))) ->
  (hit : LocatedActionOccurrence action (swappedTrace (terminalResult (windowThirdNode window))) **
    (locatedActionOrdinal hit = S (S (S (transitionCount (appendTransitions earlier core)))) + locatedActionOrdinal local,
     transitionTag (locatedTransition hit) = transitionTag (locatedTransition local),
     R246ControlBirthReadback name key world error value nameEq
       (finiteDerivationOccurrenceCorrespondence (DPair.fst (r245ThirdWindowOperational window))) controlled hit))
r246WindowSuffixControl protocol nameEq keyEq window bundle unique controlled control local =
  case r246ContinuationLocation (r246ThirdContinuation (windowSecondSegments window) (windowThirdNode window)) local of
    (hit ** (ordinal, tag)) => (hit ** (ordinal, tag,
      r246WindowLinkedControl protocol nameEq keyEq window bundle unique controlled control hit))
