module DGamma.L2R60OwnerScriptAmbient

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerWriteScript

%default total
%unbound_implicits off

||| Every admitted write script preserves the ambient state.
export
0 ownerScriptAmbient : (actor : Nat) -> (script : List (CoeffectContext Bool (\_ => Unit))) ->
  (origin : EffectState Nat Bool (\_ => Unit) Unit) -> effectAmbient (applyOwnerWriteScript actor script origin) = effectAmbient origin
ownerScriptAmbient actor [] origin = Refl
ownerScriptAmbient actor (table :: later) origin = ownerScriptAmbient actor later
  (setEffectTable @{fst fixtureDictionaries} actor table origin)
