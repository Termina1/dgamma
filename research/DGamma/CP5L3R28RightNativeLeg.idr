module DGamma.CP5L3R28RightNativeLeg

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12CertifyFullNative
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12FixtureDiscardPlan
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R28ExtendDiscardPlan
import DGamma.CP5L3R28RightReach
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Reify the extended plan on the actual 21-edge right tape. The two
||| removals advance the native index rather than merely deleting roster data.
public export
0 l3r28RightNativeLeg : L3R12NativeDiscardSegment (the (DecEq Nat) %search) 0 emptyRegistrationIndex
  (DPair.fst (DPair.snd l3r28RightReach)) 21
  (l3r12RawDiscardIndex (the (DecEq Nat) %search) 2 19
    (l3r12RawDiscardIndex (the (DecEq Nat) %search) 19 0 emptyRegistrationIndex (l3r7FixtureWord True))
    [ORemove 3, ORemove 1])
  (the (Transitions (DPair.fst l3r28RightReach) (DPair.fst l3r28RightReach)) NoTransitions)
l3r28RightNativeLeg = l3r12CertifyFullNative
  (l3r28ExtendDiscardPlan (l3r12FixtureDiscardPlan True) (L3R12PlanSkip Refl (L3R12PlanSkip Refl L3R12PlanEnd)))
  (DPair.snd (DPair.snd l3r28RightReach))
