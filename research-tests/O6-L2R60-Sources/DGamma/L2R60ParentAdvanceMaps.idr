module DGamma.L2R60ParentAdvanceMaps

import Data.List
import Data.List.Elem
import Data.Fin
import Data.Nat
import Decidable.Decidable
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60NoProvisionRead

%default total
%unbound_implicits off

||| All three actual Parent0 successful advances in the retained stem.
||| Registered callbacks have empty provisions and no provider reads.
export
0 parentAdvanceMaps :
  (OwnerEffectShape 0 (partialEffectMap (siblingEdge 3)),
   OwnerEffectShape 0 (partialEffectMap (siblingEdge 5)),
   OwnerEffectShape 0 (partialEffectMap (siblingEdge 7)))
parentAdvanceMaps = (OverwritesEffect emptyContext first, OverwritesEffect emptyContext second, OverwritesEffect emptyContext last)
  where
    0 first : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      partialEffectMap (siblingEdge 3) state = Just (setEffectTable @{fst fixtureDictionaries} 0 emptyContext state)
    first (MkEffectState () rows) = rewrite noProvisionReadsEmpty
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) (rows 0)) in Refl

    0 second : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      partialEffectMap (siblingEdge 5) state = Just (setEffectTable @{fst fixtureDictionaries} 0 emptyContext state)
    second (MkEffectState () rows) = rewrite noProvisionReadsEmpty
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) (rows 0)) in Refl

    0 last : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      partialEffectMap (siblingEdge 7) state = Just (setEffectTable @{fst fixtureDictionaries} 0 emptyContext state)
    last (MkEffectState () rows) = rewrite noProvisionReadsEmpty
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (MkCoeffectSpec [] UniqueNil) (rows 0)) in Refl
