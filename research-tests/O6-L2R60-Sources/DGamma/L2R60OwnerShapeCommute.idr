module DGamma.L2R60OwnerShapeCommute

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Unified
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60OwnerPutsCommute

%default total
%unbound_implicits off

||| True pointwise Equation-54 commutation for the classified maps.
||| Fixed tables include inverse tables captured at distinct origins.
export
0 ownerShapesCommute : (left, right : Nat) -> (0 distinct : Not (left = right)) ->
  (lhs, rhs : PartialEffectMap Nat Bool (\_ => Unit) Unit) ->
  OwnerEffectShape left lhs -> OwnerEffectShape right rhs ->
  PartialCommute (EffectStateEquivalence (snd fixtureDictionaries)) lhs rhs
ownerShapesCommute left right distinct lhs rhs (KeepsEffect keeps) other =
  effectIdentityOnLeftCommutes (snd fixtureDictionaries) lhs keeps rhs
ownerShapesCommute left right distinct lhs rhs (OverwritesEffect leftTable leftWrite) (KeepsEffect keeps) =
  effectIdentityOnRightCommutes (snd fixtureDictionaries) lhs rhs keeps
ownerShapesCommute left right distinct lhs rhs (OverwritesEffect leftTable leftWrite) (OverwritesEffect rightTable rightWrite) =
  \origin => rewrite rightWrite origin in
    rewrite leftWrite (setEffectTable @{fst fixtureDictionaries} right rightTable origin) in
    rewrite leftWrite origin in
    rewrite rightWrite (setEffectTable @{fst fixtureDictionaries} left leftTable origin) in
    PartialDefined (ownerPutsCommute left right distinct leftTable rightTable origin)
