module DGamma.R244ReplayAtOwnerBoundary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import Decidable.Equality

%default total
%unbound_implicits off

||| Replay the untouched Finish, root and native continuation from the
||| actual owner-terminal / moved-Begin split using the very same diamond.
public export
0 r244ReplayAtOwnerBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  (earlier : Transitions initial coreStart) -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} ->
  {actor, root : name} -> {component : Component key value world error} ->
  (reached : Transitions initial reachedEnd) ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq
    (appendTransitions earlier core) originalTail actor root component reached) ->
  (boundary : R243OwnerBoundary name key world error value nameEq keyEq earlier core originalTail actor root component segments) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq reached ->
  PaperActivationStep (ownerTerminal boundary) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq (ownerTerminal boundary) (segmentOpening segments)) ->
  AdjacentSwapResult name key world error value protocol nameEq keyEq reached
    (appendTransitions earlier (ownerBeforeLast boundary)) (ownerTerminal boundary) (segmentOpening segments)
    (MoreTransitions (segmentFinishing segments) (MoreTransitions (segmentRoot segments) (segmentSuffix segments))) diamond
r244ReplayAtOwnerBoundary protocol nameEq keyEq earlier reached segments boundary bundle terminalActivation diamond =
  adjacentSwapSuffixSpike nameEq keyEq protocol reached (appendTransitions earlier (ownerBeforeLast boundary))
    (ownerTerminal boundary) (segmentOpening segments)
    (MoreTransitions (segmentFinishing segments) (MoreTransitions (segmentRoot segments) (segmentSuffix segments)))
    (ownerNeighborAdjacent boundary) bundle diamond
    (o19ActivationPairExternal nameEq keyEq (ownerTerminal boundary) (segmentOpening segments) terminalActivation
      (PaperBeginStep (segmentOpeningAction segments) (segmentOpeningTag segments)) diamond)
