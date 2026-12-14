module DGamma.L2R60OwnerWriteScript

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| Executable normal form of an admitted effect expression, in chronological
||| order. The proof of normalization below keeps every exact map result.
public export
applyOwnerWriteScript : (actor : Nat) -> List (CoeffectContext Bool (\_ => Unit)) ->
  EffectState Nat Bool (\_ => Unit) Unit -> EffectState Nat Bool (\_ => Unit) Unit
applyOwnerWriteScript actor [] state = state
applyOwnerWriteScript actor (table :: later) state =
  applyOwnerWriteScript actor later (setEffectTable @{fst fixtureDictionaries} actor table state)
