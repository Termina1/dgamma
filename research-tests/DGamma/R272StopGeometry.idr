module DGamma.R272StopGeometry

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268AfterMeasured
import DGamma.R268CollectResidue
import DGamma.R268EdgeWord
import DGamma.R268NativeCut
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268TerminalOwner
import DGamma.R272CoreFinish
import DGamma.R272StoppedHead
import DGamma.R272TerminalOpeningSites

%default total
%unbound_implicits off

||| Same terminal tape for the already completed opening, pending root,
||| refusal and remaining owner core. No remaining Finish does not imply
||| that the residue is lifecycle-clear or that a full block exists.
public export
record R272StopGeometry
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final, start, bound : SystemState name key value world error} {source : Transitions initial final}
  {root, owner : name} {component : Component key value world error} {origin, sourceAt, at : Nat}
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at}
  {core : Transitions start bound} (walk : R266ResidualPrefix old owner core (transitionCount core)) where
  constructor MkR272StopGeometry
  0 stopOpeningSites : R272TerminalOpeningSites owner root component sourceAt at (residualEndAt (r266ResidualEnd walk))
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))
  0 stopHead : R272StoppedHead owner (r266ResidualEnd walk)
  0 remainingWidthPositive : LT Z (transitionCount (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))))
  0 remainingFinishDecision : Dec (R272CoreFinish owner (cutBack (originalOwnerSplit (r268CollectResidue walk))))
