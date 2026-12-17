module DGamma.R272TerminalOpeningSites

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail

%default total
%unbound_implicits off

||| The already completed opening episode and the pending input coexist
||| on one terminal tape, irrespective of how much residual core was crossed.
public export
record R272TerminalOpeningSites
  {name, key, world, error : Type} {value : key -> Type}
  {initial, final : SystemState name key value world error}
  (owner, root : name) (component : Component key value world error)
  (beginAt, openedPendingAt, terminalPendingAt : Nat) (tape : Transitions initial final) where
  constructor MkR272TerminalOpeningSites
  0 reachedBegin : R239MeasuredSite (LBegin owner) LBeginTag beginAt tape
  openingFinishAt : Nat
  0 reachedOpeningFinish : R239MeasuredSite (LAdvance owner) LFinishTag openingFinishAt tape
  0 reachedPending : R239MeasuredSite (OInsert root Root component) OInsertTag terminalPendingAt tape
  0 beginBeforeOpeningFinish : LT beginAt openingFinishAt
  0 finishJustBeforeOriginalPending : S openingFinishAt = openedPendingAt
  0 openedPendingLeTerminal : LTE openedPendingAt terminalPendingAt
