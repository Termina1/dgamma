module DGamma.R258RootCursorPair

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Both genuine reached cursors, each identified with its producer's
||| actual tape (including the dependent endpoint), not two label lists.
public export
record R258RootCursorPair
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, final, afterFirst, afterSecond : SystemState name key value world error}
  (source : Transitions initial final) (firstTape : Transitions initial afterFirst) (secondTape : Transitions initial afterSecond)
  (root : name) (component : Component key value world error) (cut : Nat) where
  constructor MkR258RootCursorPair
  afterBegin : R258RootCursor name key world error value protocol nameEq keyEq source root component cut (S cut)
  afterFinish : R258RootCursor name key world error value protocol nameEq keyEq source root component cut (S (S cut))
  0 firstTapeExact : the (end : SystemState name key value world error ** Transitions initial end)
    (cursorFinal (rootCursor afterBegin) ** cursorTrace (rootCursor afterBegin)) = (afterFirst ** firstTape)
  0 secondTapeExact : the (end : SystemState name key value world error ** Transitions initial end)
    (cursorFinal (rootCursor afterFinish) ** cursorTrace (rootCursor afterFinish)) = (afterSecond ** secondTape)
