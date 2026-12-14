module DGamma.L2R60OwnerPutOther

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

||| Inspect the owner selector used by the executable map, preserving the
||| complete untouched table, not a single key's lookup or activity bit.
export
0 ownerPutOther : (observed, written : Nat) -> (0 foreign : Not (observed = written)) ->
  (table : CoeffectContext Bool (\_ => Unit)) -> (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  effectTables (setEffectTable @{fst fixtureDictionaries} written table origin) observed = effectTables origin observed
ownerPutOther observed written foreign table origin =
  case observeReleaseValue (decEq @{fst fixtureDictionaries} observed written) of
    (Yes clash ** _) => void (foreign clash)
    (No different ** read) => useNegative different read
  where
    0 useNegative : (different : Not (observed = written)) ->
      (0 read : decEq @{fst fixtureDictionaries} observed written = No different) ->
      effectTables (setEffectTable @{fst fixtureDictionaries} written table origin) observed = effectTables origin observed
    useNegative different read = rewrite read in Refl
