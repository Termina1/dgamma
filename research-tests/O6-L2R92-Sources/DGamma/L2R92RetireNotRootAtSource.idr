module DGamma.L2R92RetireNotRootAtSource

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore

%default total
%unbound_implicits off

||| Classify the actual original Retire by its looked-up ChildOf row.
||| The name 5 and the control tag alone do not decide this classification.
export
0 childRetireNotRoot : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) ->
  rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (ORetire 5) (states 3) = False
childRetireNotRoot states old = readRow (states 3) (retireSource old)
  where
    0 readRow : (state : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} 5 (registry state) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
      rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (ORetire 5) state = False
    readRow state found = rewrite found in Refl
