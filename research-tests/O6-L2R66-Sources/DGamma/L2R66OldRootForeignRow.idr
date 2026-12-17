module DGamma.L2R66OldRootForeignRow

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R66CheckedForeignRow
import DGamma.L2R66OldRootControls

%default total
%unbound_implicits off

||| Retire and Remove of Root4 preserve the queried foreign lookup.
export
0 oldRootForeignRow : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (controls : OldRootControls start) -> (other : Nat) -> (0 apart : Not (other = 4)) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} other (registry (oldCleared controls)) =
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} other (registry start)
oldRootForeignRow {start} controls other apart =
  trans (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) other (ORemove 4) ORemoveTag
    (oldMarked controls) (oldCleared controls) apart (clearedEdge controls))
    (checkedForeignRow (fst fixtureDictionaries) (snd fixtureDictionaries) other (ORetire 4) ORetireTag
      start (oldMarked controls) apart (markedEdge controls))
