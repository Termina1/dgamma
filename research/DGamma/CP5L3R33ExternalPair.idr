module DGamma.CP5L3R33ExternalPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R12CheckedHead
import DGamma.CP5L3R12UnconsCheckedWord
import DGamma.CP5L3R12ExternalHeadFlag
import DGamma.CP5L3R12ReflectExternalHead
import DGamma.CP5L3R12RootControlFlag
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetireSourceParent
import DGamma.CP5L3R33RetiredFork
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Walk the very same native prefix on both sides. The matched roots retain
||| their physical stamps, and the private controls are skipped only locally.
public export
0 l3r33ExternalPair :
  ( SameExternalOrchestration (the (DecEq Nat) %search)
      (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork),
    ExternalRootBirthCorrespondence identityRegistrationGenerationBijection 0
      (DPair.fst (DPair.snd (l3r21RetainedReach True))) 0 (rightTape l3r33ActualFork) )
l3r33ExternalPair = pack l3r33ActualFork l3r33RetireSourceParent
  where
    0 notRoot : {before, afterState : SystemState Nat Void (const Unit) Unit Void} ->
      (step : Transition before afterState) ->
      l3r12ExternalHeadFlag (the (DecEq Nat) %search) before (transitionAction step) = False ->
      Not (RootOrchestrationStep (the (DecEq Nat) %search) step)
    notRoot step denied actual = case trans (sym denied) (snd (l3r12ReflectExternalHead (the (DecEq Nat) %search) step) actual) of
      Refl impossible

    0 externalPrefix : {first, cut, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
      (prior : Transitions first cut) -> (leftSuffix : Transitions cut endL) -> (rightSuffix : Transitions cut endR) ->
      SameExternalOrchestration (the (DecEq Nat) %search) leftSuffix rightSuffix ->
      SameExternalOrchestration (the (DecEq Nat) %search)
        (appendTransitions prior leftSuffix) (appendTransitions prior rightSuffix)
    externalPrefix NoTransitions _ _ ends = ends
    externalPrefix {first} (MoreTransitions step rest) tailL tailR ends =
      observed (l3r12ExternalHeadFlag (the (DecEq Nat) %search) first (transitionAction step)) Refl
        (externalPrefix rest tailL tailR ends)
      where
        0 observed : (flag : Bool) ->
          l3r12ExternalHeadFlag (the (DecEq Nat) %search) first (transitionAction step) = flag ->
          SameExternalOrchestration (the (DecEq Nat) %search) (appendTransitions rest tailL) (appendTransitions rest tailR) ->
          SameExternalOrchestration (the (DecEq Nat) %search)
            (MoreTransitions step (appendTransitions rest tailL)) (MoreTransitions step (appendTransitions rest tailR))
        observed False readback later = SkipLeftInternal step (appendTransitions rest tailL) (notRoot step readback)
          (SkipRightInternal step (appendTransitions rest tailR) (notRoot step readback) later)
        observed True readback later = MatchExternalInput (transitionAction step)
          step (appendTransitions rest tailL) (fst (l3r12ReflectExternalHead (the (DecEq Nat) %search) step) readback)
          step (appendTransitions rest tailR) (fst (l3r12ReflectExternalHead (the (DecEq Nat) %search) step) readback)
          Refl Refl later

    0 rootPrefix : {first, cut, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
      (site : Nat) -> (prior : Transitions first cut) -> (tailL : Transitions cut endL) -> (tailR : Transitions cut endR) ->
      ((n : Nat) -> ExternalRootBirthCorrespondence identityRegistrationGenerationBijection n tailL n tailR) ->
      ExternalRootBirthCorrespondence identityRegistrationGenerationBijection site
        (appendTransitions prior tailL) site (appendTransitions prior tailR)
    rootPrefix site NoTransitions _ _ ends = ends site
    rootPrefix site (MoreTransitions step rest) tailL tailR ends =
      headKind (transitionAction step) Refl (rootPrefix (S site) rest tailL tailR ends)
      where
        0 headKind : (action : Action Nat Void (const Unit) Unit Void) -> transitionAction step = action ->
          ExternalRootBirthCorrespondence identityRegistrationGenerationBijection (S site)
            (appendTransitions rest tailL) (S site) (appendTransitions rest tailR) ->
          ExternalRootBirthCorrespondence identityRegistrationGenerationBijection site
            (MoreTransitions step (appendTransitions rest tailL)) site (MoreTransitions step (appendTransitions rest tailR))
        headKind action exact later = selectRoot action exact
          where
            0 skip : (act : Action Nat Void (const Unit) Unit Void) -> transitionAction step = act ->
              isExternalRootBirthAction act = False ->
              ExternalRootBirthCorrespondence identityRegistrationGenerationBijection site
                (MoreTransitions step (appendTransitions rest tailL)) site (MoreTransitions step (appendTransitions rest tailR))
            skip act eq nonRoot = SkipLeftNonExternalRootBirth act step (appendTransitions rest tailL) eq nonRoot
              (SkipRightNonExternalRootBirth act step (appendTransitions rest tailR) eq nonRoot later)

            0 selectRoot : (act : Action Nat Void (const Unit) Unit Void) -> transitionAction step = act ->
              ExternalRootBirthCorrespondence identityRegistrationGenerationBijection site
                (MoreTransitions step (appendTransitions rest tailL)) site (MoreTransitions step (appendTransitions rest tailR))
            selectRoot (OInsert n Root c) eq = MatchExternalRootBirth step (appendTransitions rest tailL)
              step (appendTransitions rest tailR) eq eq Refl later
            selectRoot act@(OInsert _ (ChildOf _) _) eq = skip act eq Refl
            selectRoot act@(ORetire _) eq = skip act eq Refl
            selectRoot act@(ORemove _) eq = skip act eq Refl
            selectRoot act@(LBegin _) eq = skip act eq Refl
            selectRoot act@(LAdvance _) eq = skip act eq Refl
            selectRoot act@(LDivert _) eq = skip act eq Refl
            selectRoot act@(LLeave _) eq = skip act eq Refl
            selectRoot act@(LUnload _) eq = skip act eq Refl

    0 pack : {leftEnd : SystemState Nat Void (const Unit) Unit Void} ->
      {left : Transitions (MkSystemState () emptyContext) leftEnd} -> (forked : L3R33RetiredFork left) ->
      (0 parentRead : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 2 (registry (atFork forked))) = Just (ChildOf 0)) ->
      (SameExternalOrchestration (the (DecEq Nat) %search) left (rightTape forked),
       ExternalRootBirthCorrespondence identityRegistrationGenerationBijection 0 left 0 (rightTape forked))
    pack {left} (MkL3R33RetiredFork source _ prior _ _ suffix splitL afterRetirement fires right splitR _) parentRead =
      case l3r12UnconsCheckedWord suffix of
        L3R12Uncons {middle = opened} begins _ beginAction rest => case l3r12UnconsCheckedWord rest of
          L3R12Uncons finishes _ finishAction ending => case ending of
            L3R7CheckedEnd => serve begins finishes
              (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) (ORetire 2) ORetireTag fires)
              splitL splitR beginAction finishAction Refl
      where
        0 serve : {opened : SystemState Nat Void (const Unit) Unit Void} -> (begins : Transition source opened) -> (finishes : Transition opened leftEnd) ->
          (retires : Transition source afterRetirement) ->
          appendTransitions prior (MoreTransitions begins (MoreTransitions finishes NoTransitions)) = left ->
          right = appendTransitions prior (MoreTransitions retires NoTransitions) ->
          transitionAction begins = LBegin 2 -> transitionAction finishes = LAdvance 2 -> transitionAction retires = ORetire 2 ->
          (SameExternalOrchestration (the (DecEq Nat) %search) left right,
           ExternalRootBirthCorrespondence identityRegistrationGenerationBijection 0 left 0 right)
        serve begins finishes retires joinL joinR beginAction finishAction retireAction =
          replace {p = \rightSide => (SameExternalOrchestration (the (DecEq Nat) %search) left rightSide,
             ExternalRootBirthCorrespondence identityRegistrationGenerationBijection 0 left 0 rightSide)} (sym joinR)
            (replace {p = \leftSide => (SameExternalOrchestration (the (DecEq Nat) %search) leftSide
                 (appendTransitions prior (MoreTransitions retires NoTransitions)),
               ExternalRootBirthCorrespondence identityRegistrationGenerationBijection 0 leftSide 0
                 (appendTransitions prior (MoreTransitions retires NoTransitions)))} joinL
              (externalPrefix prior (MoreTransitions begins (MoreTransitions finishes NoTransitions))
                (MoreTransitions retires NoTransitions)
                (SkipLeftInternal begins _ (notRoot begins (rewrite beginAction in Refl))
                  (SkipLeftInternal finishes _ (notRoot finishes (rewrite finishAction in Refl))
                    (SkipRightInternal retires _ (notRoot retires
                      (rewrite retireAction in rewrite parentRead in Refl)) SameExternalOrchestrationEnd))),
               rootPrefix 0 prior (MoreTransitions begins (MoreTransitions finishes NoTransitions))
                 (MoreTransitions retires NoTransitions)
                 (\site => SkipLeftNonExternalRootBirth (LBegin 2) begins _ beginAction Refl
                   (SkipLeftNonExternalRootBirth (LAdvance 2) finishes _ finishAction Refl
                     (SkipRightNonExternalRootBirth (ORetire 2) retires _ retireAction Refl ExternalRootBirthCorrespondenceEnd)))))
