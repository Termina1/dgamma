module DGamma.L2R92PacketNonRootSources

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| Actual action/source classification required at each crossing edge.
||| The Retire and Remove fields inspect their own pre-transition rows.
public export
record PacketNonRootSources (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkPacketNonRootSources
  0 insertNotRoot : rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries)
    (OInsert 5 (ChildOf 2) (smallComponent False)) (states 0) = False
  0 beginNotRoot : rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (LBegin 2) (states 1) = False
  0 advanceNotRoot : rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (LAdvance 2) (states 2) = False
  0 retireNotRoot : rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (ORetire 5) (states 3) = False
  0 removeNotRoot : rootInputAtSource Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (ORemove 5) (states 4) = False
