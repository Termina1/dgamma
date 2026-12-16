module DGamma.CP5L3R9FirstRetirement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat

%default total
%unbound_implicits off

||| First physical retirement of the selected raw name at or after the cut.
||| The cut will be instantiated at one past the authenticated birth.
public export
record L3R9FirstRetirement
  {name, key, world, error : Type} {value : key -> Type}
  {initial, finalState : SystemState name key value world error}
  (selected : name) (cut : Nat) (tape : Transitions initial finalState) where
  constructor MkL3R9FirstRetirement
  retirementOrdinal : Nat
  0 retirementAtOrAfterCut : LTE cut retirementOrdinal
  0 retirementReadback : rawClosingActionAt name key world error value retirementOrdinal tape = Just (ORetire selected)
  0 retirementFirst : (other : Nat) -> LTE cut other ->
    rawClosingActionAt name key world error value other tape = Just (ORetire selected) -> LTE retirementOrdinal other
