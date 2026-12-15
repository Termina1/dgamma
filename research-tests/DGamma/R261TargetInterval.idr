module DGamma.R261TargetInterval

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259PhysicalWord
import DGamma.R259RootRun
import DGamma.R261RunEndsAt
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Native target interval [position, position + length word), with the
||| same pending root (including its original ordinal) at the right cut.
||| The cursor already carries the reached bundle on this terminal tape.
||| This does not claim a dependent three-way split or an attached block.
public export
record R261TargetInterval
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, position, fuel : Nat}
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position}
  (word : List (Action name key value world error, RuleTag)) (run : R259RootRun fuel packet) where
  constructor MkR261TargetInterval
  targetRootOrdinal : Nat
  targetRootCursor : R258RootCursor name key world error value protocol nameEq keyEq source root component origin targetRootOrdinal
  0 targetTerminal : R261RunEndsAt run targetRootCursor
  0 targetWidth : targetRootOrdinal = position + length word
  0 targetActivation : R259PhysicalWord (cursorTrace (rootCursor targetRootCursor)) position word
  0 targetPendingRoot : R239MeasuredSite (OInsert root Root component) OInsertTag (position + length word)
    (cursorTrace (rootCursor targetRootCursor))
