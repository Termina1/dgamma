module DGamma.L2R92RemoveNotRootAtSource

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

||| Classify the actual original Remove by its looked-up ChildOf row.
||| The name 5 and the control tag alone do not decide this classification.
export
0 childRemoveNotRoot : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) ->
  rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (ORemove 5) (states 4) = False
childRemoveNotRoot states old = readRow (states 4) (removeSource old)
  where
    0 readRow : (state : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} 5 (registry state) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) ->
      rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (ORemove 5) state = False
    readRow state found = rewrite found in Refl
