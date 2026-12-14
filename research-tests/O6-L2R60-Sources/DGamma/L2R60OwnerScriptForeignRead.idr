module DGamma.L2R60OwnerScriptForeignRead

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerPutOther
import DGamma.L2R60OwnerWriteScript

%default total
%unbound_implicits off

||| All the selected owner's writes leave every foreign row intact, even
||| when the script includes several different captured inverse payloads.
export
0 ownerScriptForeignRead : (observed, actor : Nat) -> (0 foreign : Not (observed = actor)) ->
  (script : List (CoeffectContext Bool (\_ => Unit))) -> (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  effectTables (applyOwnerWriteScript actor script origin) observed = effectTables origin observed
ownerScriptForeignRead observed actor foreign [] origin = Refl
ownerScriptForeignRead observed actor foreign (table :: later) origin =
  trans (ownerScriptForeignRead observed actor foreign later
    (setEffectTable @{fst fixtureDictionaries} actor table origin)) (ownerPutOther observed actor foreign table origin)
