module DGamma.R266ResidualTerminal

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Cursor reached after all successful nodes, possibly just before a
||| refusal. The chain goes from exactly the residual traversal's start.
public export
record R266ResidualTerminal
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, position : Nat}
  (start : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) where
  constructor MkR266ResidualTerminal
  residualEndAt : Nat
  terminalRoot : R258RootCursor name key world error value protocol nameEq keyEq source root component origin residualEndAt
  0 residualHistory : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace (rootCursor start)) (cursorTrace (rootCursor terminalRoot))
