module DGamma.R268TerminalOwner

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R266CoreSites
import DGamma.R266ResidualTerminal
import DGamma.R268NativeCut

%default total
%unbound_implicits off

||| The unprocessed part is a literal suffix of the original owner core,
||| not of the source bundle. All its sites are on the terminal tape and
||| start immediately after that tape's measured pending root.
public export
record R268TerminalOwner
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final, first, bound : SystemState name key value world error}
  {source : Transitions initial final} {root : name} {component : Component key value world error} {origin, at : Nat}
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at}
  (core : Transitions first bound) (crossed : Nat) (terminal : R266ResidualTerminal old) where
  constructor MkR268TerminalOwner
  0 originalOwnerSplit : R268NativeCut core crossed
  0 terminalOwnerSites : R266CoreSites (cutBack originalOwnerSplit)
    (cursorTrace (rootCursor (terminalRoot terminal))) (S (residualEndAt terminal))
