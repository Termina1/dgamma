module DGamma.CP5L3R21RegistrationTree

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R12CheckedHead
import DGamma.CP5L3R12FoldLeftNative
import DGamma.CP5L3R12FoldRightNative
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R12UnconsCheckedWord
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RegistrationEventMatch
import DGamma.CP5L3R21RegistrationPost
import DGamma.CP5L3R21RegistrationPrefix
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SurvivingEvent
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Fold the four real native skip-only spines around the retained pair.
||| CP3 queues the actual left birth and consumes it at the actual right
||| birth. Neither trajectory classifies either stamp as discarded.
public export
0 l3r21RegistrationTree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search)
  (snd l3r21FixedMaps) (DPair.fst (DPair.snd (l3r21RetainedReach False)))
  (DPair.fst (DPair.snd (l3r21RetainedReach True)))
l3r21RegistrationTree = case l3r21RegistrationPrefix False of
  (_ ** _ ** (nativeL, beforeL)) => case l3r21RegistrationPrefix True of
    (_ ** _ ** (nativeR, beforeR)) => case l3r12UnconsCheckedWord nativeL of
      L3R12Uncons edgeL tailL exactL afterL => case l3r12UnconsCheckedWord nativeR of
        L3R12Uncons edgeR tailR exactR afterR => MkRegistrationCorrespondenceByGeneration _ _
          (l3r12FoldLeftNative beforeL (l3r12FoldRightNative beforeR
            (QueueLeftGeneratedRegistration edgeL tailL exactL (l3r21SurvivingEvent False afterL)
              (MatchRightWithPendingLeft edgeR tailR exactR (l3r21SurvivingEvent True afterR)
                [] eventL [] l3r21RegistrationEventMatch
                (l3r12FoldLeftNative (l3r21RegistrationPost False postL afterL)
                  (l3r12FoldRightNative (l3r21RegistrationPost True postR afterR) RegistrationCorrespondenceEnd))))))
  where
    sourceIndex : Bool -> RegistrationIndexState Nat
    sourceIndex order = l3r12RawDiscardIndex (the (DecEq Nat) %search) (if order then 5 else 3) 0
      emptyRegistrationIndex (l3r21RetainedWord order)

    eventL : RegistrationEvent Nat Void Unit Void (const Unit)
    eventL = registrationEventAt @{the (DecEq Nat) %search} 3 (sourceIndex False) 1 0 (l3r7FixtureComponent 3)

    postL : RegistrationIndexState Nat
    postL = advanceSurvivingRegistrationIndex @{the (DecEq Nat) %search} 3 1 0 (l3r7FixtureComponent 3) (sourceIndex False)

    postR : RegistrationIndexState Nat
    postR = advanceSurvivingRegistrationIndex @{the (DecEq Nat) %search} 5 2 0 (l3r7FixtureComponent 3) (sourceIndex True)
