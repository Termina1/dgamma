module DGamma.L2R60OwnerScriptOwnRead

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerPutSelf
import DGamma.L2R60OwnerWriteScript

%default total
%unbound_implicits off

||| A write script's selected row is determined by the selected input row.
||| No equality of whole effect functions is needed or assumed.
export
0 ownerScriptOwnRead : (actor : Nat) -> (script : List (CoeffectContext Bool (\_ => Unit))) ->
  (left, right : EffectState Nat Bool (\_ => Unit) Unit) ->
  (0 same : effectTables left actor = effectTables right actor) ->
  effectTables (applyOwnerWriteScript actor script left) actor = effectTables (applyOwnerWriteScript actor script right) actor
ownerScriptOwnRead actor [] left right same = same
ownerScriptOwnRead actor (table :: later) left right same = ownerScriptOwnRead actor later
  (setEffectTable @{fst fixtureDictionaries} actor table left) (setEffectTable @{fst fixtureDictionaries} actor table right)
  (trans (ownerPutSelf actor table left) (sym (ownerPutSelf actor table right)))
