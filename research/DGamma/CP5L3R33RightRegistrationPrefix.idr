module DGamma.CP5L3R33RightRegistrationPrefix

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
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RightChecked
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native right scanner prefix up to the exact original OInsert 2.
public export
0 l3r33RightRegistrationPrefix :
  (cut : SystemState Nat Void (const Unit) Unit Void **
    suffix : Transitions cut (afterRetire l3r33ActualFork) **
    (L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
       [OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3), LAdvance 0, LAdvance 0, ORetire 2] suffix,
     L3R12NativeDiscardSegment (the (DecEq Nat) %search) 0 emptyRegistrationIndex (rightTape l3r33ActualFork) 5
       (l3r12RawDiscardIndex (the (DecEq Nat) %search) 5 0 emptyRegistrationIndex (l3r21RetainedWord True)) suffix))
l3r33RightRegistrationPrefix = l3r12CertifyNativeSegment plan l3r33RightChecked
  where
    0 plan : L3R12DiscardPlan (the (DecEq Nat) %search) 0 emptyRegistrationIndex
      [OInsert 0 Root (l3r7FixtureComponent 1), OInsert 4 Root (l3r7FixtureComponent 2),
       LBegin 4, LAdvance 4, LBegin 0, OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3),
       LAdvance 0, LAdvance 0, ORetire 2] 5
      (l3r12RawDiscardIndex (the (DecEq Nat) %search) 5 0 emptyRegistrationIndex (l3r21RetainedWord True))
      [OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3), LAdvance 0, LAdvance 0, ORetire 2]
    plan = L3R12PlanSkip Refl (L3R12PlanSkip Refl (L3R12PlanSkip Refl
      (L3R12PlanSkip Refl (L3R12PlanSkip Refl L3R12PlanEnd))))
