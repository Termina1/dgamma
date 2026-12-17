module DGamma.L2R60OwnerWriteScriptAppend

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerWriteScript

%default total
%unbound_implicits off

||| Exact equality, not merely pointwise equivalence: the compiled script
||| retains the chronological order of all of the actor's table writes.
export
0 ownerScriptAppend : (actor : Nat) -> (before, after : List (CoeffectContext Bool (\_ => Unit))) ->
  (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  applyOwnerWriteScript actor (before ++ after) origin =
    applyOwnerWriteScript actor after (applyOwnerWriteScript actor before origin)
ownerScriptAppend actor [] after origin = Refl
ownerScriptAppend actor (table :: later) after origin = ownerScriptAppend actor later after
  (setEffectTable @{fst fixtureDictionaries} actor table origin)
