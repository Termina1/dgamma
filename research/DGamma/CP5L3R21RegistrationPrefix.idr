module DGamma.CP5L3R21RegistrationPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R12CertifyNativeSegment
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Independently walk the production registration index up to the exact
||| retained birth. Every edge in this prefix is a non-generated-registration
||| skip, with no supplied cross-tape match or endpoint equivalence.
public export
0 l3r21RegistrationPrefix : (side : Bool) ->
  (cut : SystemState Nat Void (const Unit) Unit Void **
    suffix : Transitions cut (DPair.fst (l3r21RetainedReach side)) **
    ( L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (drop (if side then 5 else 3) (l3r21RetainedWord side)) suffix,
      L3R12NativeDiscardSegment (the (DecEq Nat) %search) 0 emptyRegistrationIndex
        (DPair.fst (DPair.snd (l3r21RetainedReach side))) (if side then 5 else 3)
        (l3r12RawDiscardIndex (the (DecEq Nat) %search) (if side then 5 else 3) 0 emptyRegistrationIndex
          (l3r21RetainedWord side)) suffix ))
l3r21RegistrationPrefix side = l3r12CertifyNativeSegment (plan side) (DPair.snd (DPair.snd (l3r21RetainedReach side)))
  where
    0 plan : (order : Bool) -> L3R12DiscardPlan (the (DecEq Nat) %search) 0 emptyRegistrationIndex
      (l3r21RetainedWord order) (if order then 5 else 3)
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) (if order then 5 else 3) 0 emptyRegistrationIndex
        (l3r21RetainedWord order)) (drop (if order then 5 else 3) (l3r21RetainedWord order))
    plan False = L3R12PlanSkip Refl (L3R12PlanSkip Refl (L3R12PlanSkip Refl L3R12PlanEnd))
    plan True = L3R12PlanSkip Refl (L3R12PlanSkip Refl (L3R12PlanSkip Refl
      (L3R12PlanSkip Refl (L3R12PlanSkip Refl L3R12PlanEnd))))
