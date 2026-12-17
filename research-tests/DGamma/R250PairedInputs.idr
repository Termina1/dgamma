module DGamma.R250PairedInputs

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R250PairedBirth
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import DGamma.R250BirthTails
import DGamma.R250PairedExternal
import DGamma.R250ResumeBirthScan
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native same inputs: both scans really queue/match Child3 at 3@4,
||| below Parent0's 0@0 activation opened at cut 3, at its first position.
||| The two live indices are independently returned by the suffix scan.
public export
0 r250PairedInputs :
  (inputs : SameOrchestrationModuloGenerated r45NameEq r45KeyEq (r250PairedTape False) (r250PairedTape True) **
    (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
     currentNameBijection (endpointRenaming inputs) = identityNameBijection))
r250PairedInputs = case r250ResumeBirthScan 5 postBirth of
  (leftIndex ** rightIndex ** (tailTree, liveLeft, liveRight, tailRoots)) =>
    (MkSameOrchestrationModuloGenerated identityRegistrationGenerationBijection r250PairedExternal
      (coupleRoots tailRoots) (tree leftIndex rightIndex tailTree)
      (MkCurrentEndpointRenaming identityNameBijection
        (\selected, row, found, root => Refl) (\selected, row, found, root => Refl)
        (\selected, stamp, found => Right (stamp ** (Refl, trans
          (cong (lookupCurrentGeneration @{r45NameEq} selected) (trans liveRight (sym liveLeft))) found)))
        (\selected, stamp, found => Right (stamp ** (Refl, trans
          (cong (lookupCurrentGeneration @{r45NameEq} selected) (trans liveLeft (sym liveRight))) found))))
      ** (Refl, Refl))
  where
    preBirth : RegistrationIndexState Nat
    preBirth = advanceRegistrationIndex @{r45NameEq} 3 (transitionAction (r250NativeEdge 3))
      (advanceRegistrationIndex @{r45NameEq} 2 (transitionAction (r250NativeEdge 2))
        (advanceRegistrationIndex @{r45NameEq} 1 (transitionAction (r250NativeEdge 1))
          (advanceRegistrationIndex @{r45NameEq} 0 (transitionAction (r250NativeEdge 0)) emptyRegistrationIndex)))

    postBirth : RegistrationIndexState Nat
    postBirth = advanceSurvivingRegistrationIndex @{r45NameEq} 4 3 0 r45Child preBirth

    activation : RegistrationActivation Nat
    activation = MkRegistrationActivation (MkRegistrationGeneration 0 0) 3

    0 coupleRoots : ExternalRootBirthCorrespondence identityRegistrationGenerationBijection
      5 (afterRegistration (fst (r250PairedBirth False))) 5 (afterRegistration (fst (r250PairedBirth True))) ->
      ExternalRootBirthCorrespondence identityRegistrationGenerationBijection 0 (r250PairedTape False) 0 (r250PairedTape True)
    coupleRoots suffix = MatchExternalRootBirth (r250NativeEdge 0) _ (r250NativeEdge 0) _ Refl Refl Refl
      (MatchExternalRootBirth (r250NativeEdge 1) _ (r250NativeEdge 1) _ Refl Refl Refl
        (MatchExternalRootBirth (r250NativeEdge 2) _ (r250NativeEdge 2) _ Refl Refl Refl
          (SkipLeftNonExternalRootBirth (LBegin 0) (r250NativeEdge 3) _ Refl Refl
            (SkipRightNonExternalRootBirth (LBegin 0) (r250NativeEdge 3) _ Refl Refl
              (SkipLeftNonExternalRootBirth (OInsert 3 (ChildOf 0) r45Child) (r250NativeEdge 4) _ Refl Refl
                (SkipRightNonExternalRootBirth (OInsert 3 (ChildOf 0) r45Child) (r250NativeEdge 4) _ Refl Refl suffix))))))

    0 matchBirth : {leftIndex, rightIndex : RegistrationIndexState Nat} ->
      RegistrationTraceCorrespondence r45NameEq identityRegistrationGenerationBijection 5 postBirth
        (afterRegistration (fst (r250PairedBirth False))) leftIndex
        5 postBirth (afterRegistration (fst (r250PairedBirth True))) rightIndex [] [] ->
      RegistrationTraceCorrespondence r45NameEq identityRegistrationGenerationBijection 4 preBirth
        (MoreTransitions (r250NativeEdge 4) (afterRegistration (fst (r250PairedBirth False)))) leftIndex
        4 preBirth (MoreTransitions (r250NativeEdge 4) (afterRegistration (fst (r250PairedBirth True)))) rightIndex [] []
    matchBirth tailTree =
      QueueLeftGeneratedRegistration (r250NativeEdge 4) (afterRegistration (fst (r250PairedBirth False))) Refl
        (MkSurvivingRegistration activation Refl (snd (r250BirthTails False)))
        (MatchRightWithPendingLeft (r250NativeEdge 4) (afterRegistration (fst (r250PairedBirth True))) Refl
          (MkSurvivingRegistration activation Refl (snd (r250BirthTails True))) []
          (registrationEventAt @{r45NameEq} 4 preBirth 3 0 r45Child) []
          (MkRegistrationEventMatch Refl activation activation Refl Refl Refl Refl Refl) tailTree)

    0 tree : (leftIndex, rightIndex : RegistrationIndexState Nat) ->
      RegistrationTraceCorrespondence r45NameEq identityRegistrationGenerationBijection 5 postBirth
        (afterRegistration (fst (r250PairedBirth False))) leftIndex
        5 postBirth (afterRegistration (fst (r250PairedBirth True))) rightIndex [] [] ->
      RegistrationCorrespondenceByGeneration r45NameEq identityRegistrationGenerationBijection
        (r250PairedTape False) (r250PairedTape True)
    tree leftIndex rightIndex tailTree = MkRegistrationCorrespondenceByGeneration leftIndex rightIndex
      (SkipLeftNonRegistration (OInsert 0 Root r45Parent) (r250NativeEdge 0) _ Refl Refl
        (SkipLeftNonRegistration (OInsert 1 Root r45Child) (r250NativeEdge 1) _ Refl Refl
          (SkipLeftNonRegistration (OInsert 2 Root r45Child) (r250NativeEdge 2) _ Refl Refl
            (SkipLeftNonRegistration (LBegin 0) (r250NativeEdge 3) _ Refl Refl
              (SkipRightNonRegistration (OInsert 0 Root r45Parent) (r250NativeEdge 0) _ Refl Refl
                (SkipRightNonRegistration (OInsert 1 Root r45Child) (r250NativeEdge 1) _ Refl Refl
                (SkipRightNonRegistration (OInsert 2 Root r45Child) (r250NativeEdge 2) _ Refl Refl
                (SkipRightNonRegistration (LBegin 0) (r250NativeEdge 3) _ Refl Refl
                (matchBirth tailTree)))))))))
