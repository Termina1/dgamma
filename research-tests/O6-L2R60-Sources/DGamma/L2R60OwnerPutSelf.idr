module DGamma.L2R60OwnerPutSelf

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Decidable
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R42Distinct

%default total
%unbound_implicits off

||| The selected row is the full payload of the actual effect-table write.
export
0 ownerPutSelf : (actor : Nat) -> (table : CoeffectContext Bool (\_ => Unit)) ->
  (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  effectTables (setEffectTable @{fst fixtureDictionaries} actor table origin) actor = table
ownerPutSelf actor table origin = case observeReleaseValue (decEq @{fst fixtureDictionaries} actor actor) of
  (Yes same ** read) => usePositive same read
  (No different ** _) => void (different Refl)
  where
    0 usePositive : (same : actor = actor) ->
      (0 read : decEq @{fst fixtureDictionaries} actor actor = Yes same) ->
      effectTables (setEffectTable @{fst fixtureDictionaries} actor table origin) actor = table
    usePositive Refl read = rewrite read in Refl
