module DGamma.CP5L3R21RegistrationPost

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R12CertifyFullNative
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R21RetainedWord
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Skip all actual edges after the single retained birth, starting at an
||| arbitrary input index. No new registrations occur in these suffix words.
public export
0 l3r21RegistrationPost : (side : Bool) ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  (start : RegistrationIndexState Nat) ->
  L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (drop (if side then 6 else 4) (l3r21RetainedWord side)) tape ->
  L3R12NativeDiscardSegment (the (DecEq Nat) %search) (if side then 6 else 4) start tape 10
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) (if side then 4 else 6) (if side then 6 else 4) start
      (drop (if side then 6 else 4) (l3r21RetainedWord side)))
    (the (Transitions end end) NoTransitions)
l3r21RegistrationPost side start native = l3r12CertifyFullNative (plan side start) native
  where
    0 plan : (order : Bool) -> (index : RegistrationIndexState Nat) ->
      L3R12DiscardPlan (the (DecEq Nat) %search) (if order then 6 else 4) index
        (drop (if order then 6 else 4) (l3r21RetainedWord order)) 10
        (l3r12RawDiscardIndex (the (DecEq Nat) %search) (if order then 4 else 6) (if order then 6 else 4) index
          (drop (if order then 6 else 4) (l3r21RetainedWord order))) []
    plan False index = L3R12PlanSkip Refl (L3R12PlanSkip Refl (L3R12PlanSkip Refl
      (L3R12PlanSkip Refl (L3R12PlanSkip Refl (L3R12PlanSkip Refl L3R12PlanEnd)))))
    plan True index = L3R12PlanSkip Refl (L3R12PlanSkip Refl (L3R12PlanSkip Refl (L3R12PlanSkip Refl L3R12PlanEnd)))
