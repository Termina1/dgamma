module DGamma.CP5L3R33IdentityTree

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R12CertifyFullNative
import DGamma.CP5L3R12CheckedHead
import DGamma.CP5L3R12DiscardPlan
import DGamma.CP5L3R12FoldLeftNative
import DGamma.CP5L3R12FoldRightNative
import DGamma.CP5L3R12NativeDiscardSegment
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R12UnconsCheckedWord
import DGamma.CP5L3R21NoUnloadWord
import DGamma.CP5L3R21RegistrationPrefix
import DGamma.CP5L3R21RegistrationPost
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SurvivingEvent
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RightChecked
import DGamma.CP5L3R33RightRegistrationPrefix
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Pair the single native retained birth with itself at physical stamp 2@5,
||| matching parent 0@0 and local position; each suffix supplies survival.
public export
0 l3r33IdentityTree :
  (tree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) identityRegistrationGenerationBijection
    (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork) **
    (leftFinalGenerations tree = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)],
     rightFinalGenerations tree = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)],
     leftDeletedGenerations tree = [], rightDeletedGenerations tree = []))
l3r33IdentityTree = joinNative (l3r21RegistrationPrefix True) l3r33RightRegistrationPrefix
  where
    sourceIndex : RegistrationIndexState Nat
    sourceIndex = l3r12RawDiscardIndex (the (DecEq Nat) %search) 5 0 emptyRegistrationIndex (l3r21RetainedWord True)

    childEvent : RegistrationEvent Nat Void Unit Void (const Unit)
    childEvent = registrationEventAt @{the (DecEq Nat) %search} 5 sourceIndex 2 0 (l3r7FixtureComponent 3)

    0 equalEvent : RegistrationEventMatch identityRegistrationGenerationBijection childEvent childEvent
    equalEvent = MkRegistrationEventMatch Refl (MkRegistrationActivation (MkRegistrationGeneration 0 0) 4)
      (MkRegistrationActivation (MkRegistrationGeneration 0 0) 4) Refl Refl Refl Refl Refl

    post : RegistrationIndexState Nat
    post = advanceSurvivingRegistrationIndex @{the (DecEq Nat) %search} 5 2 0 (l3r7FixtureComponent 3) sourceIndex

    0 survivesRight : {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
      L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) [LAdvance 0, LAdvance 0, ORetire 2] tape ->
      SurvivingRegistration childEvent tape
    survivesRight checked = MkSurvivingRegistration (MkRegistrationActivation (MkRegistrationGeneration 0 0) 4)
      Refl (l3r21NoUnloadWord 0 checked [noAdvance, noAdvance, noRetire])
      where
        0 noAdvance : Not (the (Action Nat Void (const Unit) Unit Void) (LAdvance 0) = LUnload 0)
        noAdvance Refl impossible
        0 noRetire : Not (the (Action Nat Void (const Unit) Unit Void) (ORetire 2) = LUnload 0)
        noRetire Refl impossible

    0 postRight : {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
      L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) [LAdvance 0, LAdvance 0, ORetire 2] tape ->
      L3R12NativeDiscardSegment (the (DecEq Nat) %search) 6 post tape 9
        (l3r12RawDiscardIndex (the (DecEq Nat) %search) 3 6 post [LAdvance 0, LAdvance 0, ORetire 2])
        (the (Transitions end end) NoTransitions)
    postRight checked = l3r12CertifyFullNative (L3R12PlanSkip Refl (L3R12PlanSkip Refl (L3R12PlanSkip Refl L3R12PlanEnd))) checked

    0 joinNative : {leftFirst, rightFirst, leftEnd, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
      {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
      (cutL : SystemState Nat Void (const Unit) Unit Void ** suffixL : Transitions cutL leftEnd **
        (L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
           [OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3), LAdvance 0, LAdvance 0, LBegin 2, LAdvance 2] suffixL,
         L3R12NativeDiscardSegment (the (DecEq Nat) %search) 0 emptyRegistrationIndex left 5 sourceIndex suffixL)) ->
      (cutR : SystemState Nat Void (const Unit) Unit Void ** suffixR : Transitions cutR rightEnd **
        (L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search)
           [OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3), LAdvance 0, LAdvance 0, ORetire 2] suffixR,
         L3R12NativeDiscardSegment (the (DecEq Nat) %search) 0 emptyRegistrationIndex right 5 sourceIndex suffixR)) ->
      (tree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) identityRegistrationGenerationBijection left right **
        (leftFinalGenerations tree = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)],
         rightFinalGenerations tree = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)],
         leftDeletedGenerations tree = [], rightDeletedGenerations tree = []))
    joinNative leftPacket rightPacket = case leftPacket of
      (_ ** _ ** (nativeL, beforeL)) => case rightPacket of
        (_ ** _ ** (nativeR, beforeR)) => case l3r12UnconsCheckedWord nativeL of
          L3R12Uncons edgeL tailL exactL afterL => case l3r12UnconsCheckedWord nativeR of
            L3R12Uncons edgeR tailR exactR afterR =>
              (MkRegistrationCorrespondenceByGeneration _ _
                (l3r12FoldLeftNative beforeL (l3r12FoldRightNative beforeR
                  (QueueLeftGeneratedRegistration edgeL tailL exactL (l3r21SurvivingEvent True afterL)
                    (MatchRightWithPendingLeft edgeR tailR exactR (survivesRight afterR)
                      [] childEvent [] equalEvent
                      (l3r12FoldLeftNative (l3r21RegistrationPost True post afterL)
                        (l3r12FoldRightNative (postRight afterR) RegistrationCorrespondenceEnd)))))) **
                (Refl, Refl, Refl, Refl))
