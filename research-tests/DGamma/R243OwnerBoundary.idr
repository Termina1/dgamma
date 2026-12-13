module DGamma.R243OwnerBoundary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R242Segments
import Decidable.Equality

%default total
%unbound_implicits off

||| The next physical pair is the original core's terminal edge and the
||| actual moved Begin. All state indices and the entire suffix are fixed
||| by the same reached segments. This is not yet a licensed transposition.
public export
record R243OwnerBoundary
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error}
  (earlier : Transitions initial coreStart) (core : Transitions coreStart cut)
  (originalTail : Transitions oldTailStart originalEnd)
  (actor, root : name) (component : Component key value world error)
  {reached : Transitions initial reachedEnd}
  (segments : R242ThreeSegments name key world error value nameEq keyEq
    (appendTransitions earlier core) originalTail actor root component reached) where
  constructor MkR243OwnerBoundary
  ownerTerminalBefore : SystemState name key value world error
  ownerBeforeLast : Transitions coreStart ownerTerminalBefore
  ownerTerminal : Transition ownerTerminalBefore cut
  0 ownerTerminalSplit : appendTransitions ownerBeforeLast (MoreTransitions ownerTerminal NoTransitions) = core
  0 ownerTerminalInCore : OccursIn ownerTerminal core
  0 ownerNeighborAdjacent : appendTransitions (appendTransitions earlier ownerBeforeLast)
    (MoreTransitions ownerTerminal (MoreTransitions (segmentOpening segments)
      (MoreTransitions (segmentFinishing segments) (MoreTransitions (segmentRoot segments) (segmentSuffix segments))))) = reached
  0 ownerNeighborCoordinate : S (transitionCount (appendTransitions earlier ownerBeforeLast)) = transitionCount (appendTransitions earlier core)
