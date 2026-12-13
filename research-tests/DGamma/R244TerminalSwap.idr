module DGamma.R244TerminalSwap

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import Decidable.Equality

%default total
%unbound_implicits off

||| A third result on the very tape that provides the decomposition.
||| The old suffix is exactly the reached Finish, root and continuation;
||| the new suffix and its proof of checked replay are in terminalResult.
public export
record R244TerminalSwap
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error}
  (earlier : Transitions initial coreStart) (core : Transitions coreStart cut)
  (originalTail : Transitions oldTailStart originalEnd)
  (actor, root : name) (component : Component key value world error)
  {reached : Transitions initial reachedEnd}
  (segments : R242ThreeSegments name key world error value nameEq keyEq
    (appendTransitions earlier core) originalTail actor root component reached) where
  constructor MkR244TerminalSwap
  terminalBoundary : R243OwnerBoundary name key world error value nameEq keyEq earlier core originalTail actor root component segments
  0 terminalPaper : PaperActivationStep (ownerTerminal terminalBoundary)
  terminalDiamond : LocalRelationalDiamond name key world error value nameEq keyEq
    (ownerTerminal terminalBoundary) (segmentOpening segments)
  terminalResult : AdjacentSwapResult name key world error value protocol nameEq keyEq reached
    (appendTransitions earlier (ownerBeforeLast terminalBoundary)) (ownerTerminal terminalBoundary) (segmentOpening segments)
    (MoreTransitions (segmentFinishing segments) (MoreTransitions (segmentRoot segments) (segmentSuffix segments))) terminalDiamond
