module DGamma.R270ControlInWindow

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R267ControlLink
import DGamma.R267ControlPhases
import DGamma.R269LocalHit

%default total
%unbound_implicits off

||| The control acts on the linked birth's generation, and both hits are
||| distinct ordered occurrences in the same actual target image window.
public export
record R270ControlInWindow
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error}
  {source : Transitions initial sourceEnd} {target : Transitions initial targetEnd}
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target}
  (front : Transitions initial start) (segment : Transitions start end)
  {root : name} {action : Action name key value world error} {control : O19LocalControl root action}
  {hit : LocatedActionOccurrence action target} (phase : R267ControlPhases chain control hit)
  {component : Component key value world error} (birth : LocatedActionOccurrence (OInsert root Root component) target) where
  constructor MkR270ControlInWindow
  0 linkedGeneration : R267ControlLink phase birth
  birthInWindow : R269LocalHit front segment birth
  controlInWindow : R269LocalHit front segment hit
  0 orderedInWindow : LT (locatedActionOrdinal (localHit birthInWindow)) (locatedActionOrdinal (localHit controlInWindow))
