module DGamma.CP5ConfluenceRenamingCompositionSpike

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5RegistrationParentBirthSpike
import DGamma.CP5SupportedBirthCoverageSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R1InertEndpoint
import DGamma.CP5L3R5CleanInactiveRelated
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Maybe
import Decidable.Equality

%hide Data.List.index

%default total

||| Generation renamings compose without statement repair.
public export
composeGenerationBijection : RegistrationGenerationBijection name ->
  RegistrationGenerationBijection name -> RegistrationGenerationBijection name
composeGenerationBijection left right =
  MkRegistrationGenerationBijection
    (generationForward right . generationForward left)
    (generationBackward left . generationBackward right)
    (\generation =>
      trans
        (cong (generationBackward left)
          (generationLeftInverse right (generationForward left generation)))
        (generationLeftInverse left generation))
    (\generation =>
      trans
        (cong (generationForward right)
          (generationRightInverse left (generationBackward right generation)))
        (generationRightInverse right generation))

||| Current raw-name renamings compose pointwise as ordinary bijections.
public export
composeNameBijection : NameBijection name -> NameBijection name ->
  NameBijection name
composeNameBijection left right =
  MkNameBijection
    (renameForward right . renameForward left)
    (renameBackward left . renameBackward right)
    (\n => trans
      (cong (renameBackward left)
        (renameLeftInverse right (renameForward left n)))
      (renameLeftInverse left n))
    (\n => trans
      (cong (renameForward right)
        (renameRightInverse left (renameBackward right n)))
      (renameRightInverse right n))

0 composeRegistrationEventMatch :
  (leftRenaming, rightRenaming : RegistrationGenerationBijection name) ->
  {left, middle, right : RegistrationEvent name key world error value} ->
  RegistrationEventMatch leftRenaming left middle ->
  RegistrationEventMatch rightRenaming middle right ->
  RegistrationEventMatch
    (composeGenerationBijection leftRenaming rightRenaming) left right
composeRegistrationEventMatch leftRenaming rightRenaming leftMatch rightMatch =
  let 0 middleActivationSame :
        (rightMatchedActivation leftMatch = leftMatchedActivation rightMatch)
      middleActivationSame = justInjective
        (trans (sym (rightActivationPresent leftMatch))
          (leftActivationPresent rightMatch))
  in MkRegistrationEventMatch
    (trans (matchedComponent leftMatch) (matchedComponent rightMatch))
    (leftMatchedActivation leftMatch)
    (rightMatchedActivation rightMatch)
    (leftActivationPresent leftMatch)
    (rightActivationPresent rightMatch)
    (trans
      (cong (generationForward rightRenaming)
        (matchedChildGeneration leftMatch))
      (matchedChildGeneration rightMatch))
    (trans
      (cong (generationForward rightRenaming)
        (matchedParentGeneration leftMatch))
      (trans
        (cong
          (generationForward rightRenaming . activationParentGeneration)
          middleActivationSame)
        (matchedParentGeneration rightMatch)))
    (trans (matchedPerActivationPosition leftMatch)
      (matchedPerActivationPosition rightMatch))

0 noParentUnloadRejectsOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  {parent : name} -> {trace : Transitions first finalState} ->
  NoParentUnload parent trace -> ActionOccurs (LUnload parent) trace -> Void
noParentUnloadRejectsOccurrence NoParentUnloadEnd occurrence impossible
noParentUnloadRejectsOccurrence
  (NoParentUnloadStep transition rest different laterSafe)
  (ActionOccursHere transition rest unload) = different unload
noParentUnloadRejectsOccurrence
  (NoParentUnloadStep transition rest different laterSafe)
  (ActionOccursLater transition rest laterOccurrence) =
    noParentUnloadRejectsOccurrence laterSafe laterOccurrence

0 survivingDeletedRegistrationImpossible :
  {event : RegistrationEvent name key world error value} ->
  {rest : Transitions first finalState} ->
  SurvivingRegistration event rest -> DeletedClosingRegistration event rest ->
  Void
survivingDeletedRegistrationImpossible surviving deleted =
  noParentUnloadRejectsOccurrence
    (survivingParentEpisodeOpen surviving)
    (deletedParentEpisodeCloses deleted)

||| One side of the accepted asynchronous registration scanner.  This private
||| projection forgets only the interleaving and pending-list bookkeeping; it
||| retains every exact index transition and the surviving/deleted decision at
||| each generated birth.  Scanner composition will use the two projections of
||| the shared middle trace as its synchronization spine.
data RegistrationSideScan :
  (nameEq : DecEq name) ->
  (ordinal : Nat) -> (index : RegistrationIndexState name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) ->
  (finalIndex : RegistrationIndexState name) -> Type where
  RegistrationSideScanEnd :
    RegistrationSideScan nameEq ordinal index NoTransitions index
  RegistrationSideScanNonRegistration :
    (action : Action name key value world error) ->
    (transition : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    transitionAction transition = action ->
    isGeneratedRegistrationAction action = False ->
    RegistrationSideScan nameEq (S ordinal)
      (advanceRegistrationIndex @{nameEq} ordinal action index)
      rest finalIndex ->
    RegistrationSideScan nameEq ordinal index
      (MoreTransitions transition rest) finalIndex
  RegistrationSideScanDeleted :
    (transition : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    transitionAction transition = OInsert child (ChildOf parent) component ->
    DeletedClosingRegistration
      (registrationEventAt @{nameEq} ordinal index child parent component)
      rest ->
    RegistrationSideScan nameEq (S ordinal)
      (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component
        index)
      rest finalIndex ->
    RegistrationSideScan nameEq ordinal index
      (MoreTransitions transition rest) finalIndex
  RegistrationSideScanSurviving :
    (transition : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    transitionAction transition = OInsert child (ChildOf parent) component ->
    SurvivingRegistration
      (registrationEventAt @{nameEq} ordinal index child parent component)
      rest ->
    RegistrationSideScan nameEq (S ordinal)
      (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent component
        index)
      rest finalIndex ->
    RegistrationSideScan nameEq ordinal index
      (MoreTransitions transition rest) finalIndex

0 leftRegistrationSideScan :
  RegistrationTraceCorrespondence nameEq renaming
    leftOrdinal leftIndex left leftResultIndex
    rightOrdinal rightIndex right rightResultIndex pendingLeft pendingRight ->
  RegistrationSideScan nameEq leftOrdinal leftIndex left leftResultIndex
leftRegistrationSideScan RegistrationCorrespondenceEnd = RegistrationSideScanEnd
leftRegistrationSideScan
  (SkipLeftNonRegistration action transition rest actionExact notRegistration
    correspondence) =
      RegistrationSideScanNonRegistration action transition rest actionExact
        notRegistration (leftRegistrationSideScan correspondence)
leftRegistrationSideScan (SkipRightNonRegistration _ _ _ _ _ correspondence) =
  leftRegistrationSideScan correspondence
leftRegistrationSideScan
  (DiscardLeftDeletedRegistration transition rest actionExact deleted
    correspondence) =
      RegistrationSideScanDeleted transition rest actionExact deleted
        (leftRegistrationSideScan correspondence)
leftRegistrationSideScan
  (DiscardRightDeletedRegistration _ _ _ _ correspondence) =
    leftRegistrationSideScan correspondence
leftRegistrationSideScan
  (QueueLeftGeneratedRegistration transition rest actionExact surviving
    correspondence) =
      RegistrationSideScanSurviving transition rest actionExact surviving
        (leftRegistrationSideScan correspondence)
leftRegistrationSideScan
  (QueueRightGeneratedRegistration _ _ _ _ correspondence) =
    leftRegistrationSideScan correspondence
leftRegistrationSideScan
  (MatchLeftWithPendingRight transition rest actionExact surviving _ _ _ _
    correspondence) =
      RegistrationSideScanSurviving transition rest actionExact surviving
        (leftRegistrationSideScan correspondence)
leftRegistrationSideScan
  (MatchRightWithPendingLeft _ _ _ _ _ _ _ _ correspondence) =
    leftRegistrationSideScan correspondence

0 rightRegistrationSideScan :
  RegistrationTraceCorrespondence nameEq renaming
    leftOrdinal leftIndex left leftResultIndex
    rightOrdinal rightIndex right rightResultIndex pendingLeft pendingRight ->
  RegistrationSideScan nameEq rightOrdinal rightIndex right rightResultIndex
rightRegistrationSideScan RegistrationCorrespondenceEnd = RegistrationSideScanEnd
rightRegistrationSideScan (SkipLeftNonRegistration _ _ _ _ _ correspondence) =
  rightRegistrationSideScan correspondence
rightRegistrationSideScan
  (SkipRightNonRegistration action transition rest actionExact notRegistration
    correspondence) =
      RegistrationSideScanNonRegistration action transition rest actionExact
        notRegistration (rightRegistrationSideScan correspondence)
rightRegistrationSideScan
  (DiscardLeftDeletedRegistration _ _ _ _ correspondence) =
    rightRegistrationSideScan correspondence
rightRegistrationSideScan
  (DiscardRightDeletedRegistration transition rest actionExact deleted
    correspondence) =
      RegistrationSideScanDeleted transition rest actionExact deleted
        (rightRegistrationSideScan correspondence)
rightRegistrationSideScan
  (QueueLeftGeneratedRegistration _ _ _ _ correspondence) =
    rightRegistrationSideScan correspondence
rightRegistrationSideScan
  (QueueRightGeneratedRegistration transition rest actionExact surviving
    correspondence) =
      RegistrationSideScanSurviving transition rest actionExact surviving
        (rightRegistrationSideScan correspondence)
rightRegistrationSideScan
  (MatchLeftWithPendingRight _ _ _ _ _ _ _ _ correspondence) =
    rightRegistrationSideScan correspondence
rightRegistrationSideScan
  (MatchRightWithPendingLeft transition rest actionExact surviving _ _ _ _
    correspondence) =
      RegistrationSideScanSurviving transition rest actionExact surviving
        (rightRegistrationSideScan correspondence)

0 falseIsNotTrue : False = True -> Void
falseIsNotTrue Refl impossible

0 nonRegistrationCannotBeGenerated :
  {transition : Transition first middle} ->
  transitionAction transition = action ->
  isGeneratedRegistrationAction action = False ->
  transitionAction transition = OInsert child (ChildOf parent) component ->
  Void
nonRegistrationCannotBeGenerated actionExact notRegistration generatedExact =
  let actionSame = trans (sym actionExact) generatedExact
      classifiedAsGenerated = cong isGeneratedRegistrationAction actionSame
  in falseIsNotTrue (trans (sym notRegistration) classifiedAsGenerated)

||| A trace and starting index have one scanner result.  In particular, the
||| same shared-middle birth cannot be deleted by one correspondence and
||| surviving in the other: that would require and forbid the same later
||| parent unload.  This is the first synchronization theorem needed by the
||| registration-correspondence composition.
0 registrationSideScanFinalIndexUnique :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  {ordinal : Nat} -> {index : RegistrationIndexState name} ->
  {leftResult, rightResult : RegistrationIndexState name} ->
  (leftScan : RegistrationSideScan nameEq ordinal index trace leftResult) ->
  (rightScan : RegistrationSideScan nameEq ordinal index trace rightResult) ->
  leftResult = rightResult
registrationSideScanFinalIndexUnique RegistrationSideScanEnd
  RegistrationSideScanEnd = Refl
registrationSideScanFinalIndexUnique
  (RegistrationSideScanNonRegistration leftAction transition rest leftExact
    leftNotRegistration leftLater)
  (RegistrationSideScanNonRegistration rightAction transition rest rightExact
    rightNotRegistration rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => registrationSideScanFinalIndexUnique leftLater rightLater
registrationSideScanFinalIndexUnique
  (RegistrationSideScanNonRegistration action transition rest actionExact
    notRegistration later)
  (RegistrationSideScanDeleted transition rest generatedExact deleted
    rightLater) =
      void (nonRegistrationCannotBeGenerated actionExact notRegistration
        generatedExact)
registrationSideScanFinalIndexUnique
  (RegistrationSideScanNonRegistration action transition rest actionExact
    notRegistration later)
  (RegistrationSideScanSurviving transition rest generatedExact surviving
    rightLater) =
      void (nonRegistrationCannotBeGenerated actionExact notRegistration
        generatedExact)
registrationSideScanFinalIndexUnique
  (RegistrationSideScanDeleted transition rest generatedExact deleted leftLater)
  (RegistrationSideScanNonRegistration action transition rest actionExact
    notRegistration rightLater) =
      void (nonRegistrationCannotBeGenerated actionExact notRegistration
        generatedExact)
registrationSideScanFinalIndexUnique
  (RegistrationSideScanSurviving transition rest generatedExact surviving
    leftLater)
  (RegistrationSideScanNonRegistration action transition rest actionExact
    notRegistration rightLater) =
      void (nonRegistrationCannotBeGenerated actionExact notRegistration
        generatedExact)
registrationSideScanFinalIndexUnique
  (RegistrationSideScanDeleted transition rest leftExact leftDeleted leftLater)
  (RegistrationSideScanDeleted transition rest rightExact rightDeleted
    rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => registrationSideScanFinalIndexUnique leftLater rightLater
registrationSideScanFinalIndexUnique
  (RegistrationSideScanDeleted transition rest leftExact leftDeleted leftLater)
  (RegistrationSideScanSurviving transition rest rightExact rightSurviving
    rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => void (survivingDeletedRegistrationImpossible rightSurviving
          leftDeleted)
registrationSideScanFinalIndexUnique
  (RegistrationSideScanSurviving transition rest leftExact leftSurviving
    leftLater)
  (RegistrationSideScanDeleted transition rest rightExact rightDeleted
    rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => void (survivingDeletedRegistrationImpossible leftSurviving
          rightDeleted)
registrationSideScanFinalIndexUnique
  (RegistrationSideScanSurviving transition rest leftExact leftSurviving
    leftLater)
  (RegistrationSideScanSurviving transition rest rightExact rightSurviving
    rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => registrationSideScanFinalIndexUnique leftLater rightLater

0 registrationSideSurvivingEvents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  RegistrationSideScan nameEq ordinal index trace finalIndex ->
  List (RegistrationEvent name key world error value)
registrationSideSurvivingEvents RegistrationSideScanEnd = []
registrationSideSurvivingEvents
  (RegistrationSideScanNonRegistration _ _ _ _ _ later) =
    registrationSideSurvivingEvents later
registrationSideSurvivingEvents
  (RegistrationSideScanDeleted _ _ _ _ later) =
    registrationSideSurvivingEvents later
registrationSideSurvivingEvents {ordinal} {index}
  (RegistrationSideScanSurviving {child} {parent} {component}
    transition rest actionExact surviving later) =
      registrationEventAt @{nameEq} ordinal index child parent component ::
        registrationSideSurvivingEvents later

0 registrationSideSurvivingEventsUnique :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  {ordinal : Nat} -> {index : RegistrationIndexState name} ->
  {leftResult, rightResult : RegistrationIndexState name} ->
  (leftScan : RegistrationSideScan nameEq ordinal index trace leftResult) ->
  (rightScan : RegistrationSideScan nameEq ordinal index trace rightResult) ->
  registrationSideSurvivingEvents leftScan =
    registrationSideSurvivingEvents rightScan
registrationSideSurvivingEventsUnique RegistrationSideScanEnd
  RegistrationSideScanEnd = Refl
registrationSideSurvivingEventsUnique
  (RegistrationSideScanNonRegistration leftAction transition rest leftExact
    leftNotRegistration leftLater)
  (RegistrationSideScanNonRegistration rightAction transition rest rightExact
    rightNotRegistration rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => registrationSideSurvivingEventsUnique leftLater rightLater
registrationSideSurvivingEventsUnique
  (RegistrationSideScanNonRegistration action transition rest actionExact
    notRegistration later)
  (RegistrationSideScanDeleted transition rest generatedExact deleted
    rightLater) =
      void (nonRegistrationCannotBeGenerated actionExact notRegistration
        generatedExact)
registrationSideSurvivingEventsUnique
  (RegistrationSideScanNonRegistration action transition rest actionExact
    notRegistration later)
  (RegistrationSideScanSurviving transition rest generatedExact surviving
    rightLater) =
      void (nonRegistrationCannotBeGenerated actionExact notRegistration
        generatedExact)
registrationSideSurvivingEventsUnique
  (RegistrationSideScanDeleted transition rest generatedExact deleted leftLater)
  (RegistrationSideScanNonRegistration action transition rest actionExact
    notRegistration rightLater) =
      void (nonRegistrationCannotBeGenerated actionExact notRegistration
        generatedExact)
registrationSideSurvivingEventsUnique
  (RegistrationSideScanSurviving transition rest generatedExact surviving
    leftLater)
  (RegistrationSideScanNonRegistration action transition rest actionExact
    notRegistration rightLater) =
      void (nonRegistrationCannotBeGenerated actionExact notRegistration
        generatedExact)
registrationSideSurvivingEventsUnique
  (RegistrationSideScanDeleted transition rest leftExact leftDeleted leftLater)
  (RegistrationSideScanDeleted transition rest rightExact rightDeleted
    rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => registrationSideSurvivingEventsUnique leftLater rightLater
registrationSideSurvivingEventsUnique
  (RegistrationSideScanDeleted transition rest leftExact leftDeleted leftLater)
  (RegistrationSideScanSurviving transition rest rightExact rightSurviving
    rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => void (survivingDeletedRegistrationImpossible rightSurviving
          leftDeleted)
registrationSideSurvivingEventsUnique
  (RegistrationSideScanSurviving transition rest leftExact leftSurviving
    leftLater)
  (RegistrationSideScanDeleted transition rest rightExact rightDeleted
    rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => void (survivingDeletedRegistrationImpossible leftSurviving
          rightDeleted)
registrationSideSurvivingEventsUnique {ordinal} {index}
  (RegistrationSideScanSurviving {child = leftChild} {parent = leftParent}
    {component = leftComponent} transition rest leftExact leftSurviving
    leftLater)
  (RegistrationSideScanSurviving {child = rightChild} {parent = rightParent}
    {component = rightComponent} transition rest rightExact rightSurviving
    rightLater) =
      case trans (sym leftExact) rightExact of
        Refl => cong
          (registrationEventAt @{nameEq} ordinal index leftChild leftParent
            leftComponent ::)
          (registrationSideSurvivingEventsUnique leftLater rightLater)

0 leftCorrespondenceSurvivingEvents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {renaming : RegistrationGenerationBijection name} ->
  {leftFirst, leftFinal, rightFirst, rightFinal :
    SystemState name key value world error} ->
  {left : Transitions leftFirst leftFinal} ->
  {right : Transitions rightFirst rightFinal} ->
  {leftOrdinal, rightOrdinal : Nat} ->
  {leftIndex, leftResultIndex, rightIndex, rightResultIndex :
    RegistrationIndexState name} ->
  {pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)} ->
  RegistrationTraceCorrespondence nameEq renaming
    leftOrdinal leftIndex left leftResultIndex
    rightOrdinal rightIndex right rightResultIndex pendingLeft pendingRight ->
  List (RegistrationEvent name key world error value)
leftCorrespondenceSurvivingEvents RegistrationCorrespondenceEnd = []
leftCorrespondenceSurvivingEvents
  (SkipLeftNonRegistration _ _ _ _ _ correspondence) =
    leftCorrespondenceSurvivingEvents correspondence
leftCorrespondenceSurvivingEvents
  (SkipRightNonRegistration _ _ _ _ _ correspondence) =
    leftCorrespondenceSurvivingEvents correspondence
leftCorrespondenceSurvivingEvents
  (DiscardLeftDeletedRegistration _ _ _ _ correspondence) =
    leftCorrespondenceSurvivingEvents correspondence
leftCorrespondenceSurvivingEvents
  (DiscardRightDeletedRegistration _ _ _ _ correspondence) =
    leftCorrespondenceSurvivingEvents correspondence
leftCorrespondenceSurvivingEvents {leftOrdinal} {leftIndex}
  (QueueLeftGeneratedRegistration {child} {parent} {component}
    _ _ _ _ correspondence) =
      registrationEventAt @{nameEq} leftOrdinal leftIndex child parent component ::
        leftCorrespondenceSurvivingEvents correspondence
leftCorrespondenceSurvivingEvents
  (QueueRightGeneratedRegistration _ _ _ _ correspondence) =
    leftCorrespondenceSurvivingEvents correspondence
leftCorrespondenceSurvivingEvents {leftOrdinal} {leftIndex}
  (MatchLeftWithPendingRight {child} {parent} {component}
    _ _ _ _ _ _ _ _ correspondence) =
      registrationEventAt @{nameEq} leftOrdinal leftIndex child parent component ::
        leftCorrespondenceSurvivingEvents correspondence
leftCorrespondenceSurvivingEvents
  (MatchRightWithPendingLeft _ _ _ _ _ _ _ _ correspondence) =
    leftCorrespondenceSurvivingEvents correspondence

0 rightCorrespondenceSurvivingEvents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {renaming : RegistrationGenerationBijection name} ->
  {leftFirst, leftFinal, rightFirst, rightFinal :
    SystemState name key value world error} ->
  {left : Transitions leftFirst leftFinal} ->
  {right : Transitions rightFirst rightFinal} ->
  {leftOrdinal, rightOrdinal : Nat} ->
  {leftIndex, leftResultIndex, rightIndex, rightResultIndex :
    RegistrationIndexState name} ->
  {pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)} ->
  RegistrationTraceCorrespondence nameEq renaming
    leftOrdinal leftIndex left leftResultIndex
    rightOrdinal rightIndex right rightResultIndex pendingLeft pendingRight ->
  List (RegistrationEvent name key world error value)
rightCorrespondenceSurvivingEvents RegistrationCorrespondenceEnd = []
rightCorrespondenceSurvivingEvents
  (SkipLeftNonRegistration _ _ _ _ _ correspondence) =
    rightCorrespondenceSurvivingEvents correspondence
rightCorrespondenceSurvivingEvents
  (SkipRightNonRegistration _ _ _ _ _ correspondence) =
    rightCorrespondenceSurvivingEvents correspondence
rightCorrespondenceSurvivingEvents
  (DiscardLeftDeletedRegistration _ _ _ _ correspondence) =
    rightCorrespondenceSurvivingEvents correspondence
rightCorrespondenceSurvivingEvents
  (DiscardRightDeletedRegistration _ _ _ _ correspondence) =
    rightCorrespondenceSurvivingEvents correspondence
rightCorrespondenceSurvivingEvents
  (QueueLeftGeneratedRegistration _ _ _ _ correspondence) =
    rightCorrespondenceSurvivingEvents correspondence
rightCorrespondenceSurvivingEvents {rightOrdinal} {rightIndex}
  (QueueRightGeneratedRegistration {child} {parent} {component}
    _ _ _ _ correspondence) =
      registrationEventAt @{nameEq} rightOrdinal rightIndex child parent component ::
        rightCorrespondenceSurvivingEvents correspondence
rightCorrespondenceSurvivingEvents
  (MatchLeftWithPendingRight _ _ _ _ _ _ _ _ correspondence) =
    rightCorrespondenceSurvivingEvents correspondence
rightCorrespondenceSurvivingEvents {rightOrdinal} {rightIndex}
  (MatchRightWithPendingLeft {child} {parent} {component}
    _ _ _ _ _ _ _ _ correspondence) =
      registrationEventAt @{nameEq} rightOrdinal rightIndex child parent component ::
        rightCorrespondenceSurvivingEvents correspondence

||| Finite matching semantics of the scanner's two pending lists. Queue
||| constructors retain an unmatched event; match constructors remove an exact
||| pending occurrence. Thus a value indexed by `[] []` is a perfect finite
||| matching process, not merely a list of independently supplied event pairs.
data FiniteRegistrationMatchingPlan :
  (renaming : RegistrationGenerationBijection name) ->
  (pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)) -> Type where
  FiniteRegistrationMatchingEnd :
    FiniteRegistrationMatchingPlan renaming [] []
  FiniteRegistrationMatchingQueueLeft :
    (event : RegistrationEvent name key world error value) ->
    FiniteRegistrationMatchingPlan renaming (event :: pendingLeft) pendingRight ->
    FiniteRegistrationMatchingPlan renaming pendingLeft pendingRight
  FiniteRegistrationMatchingQueueRight :
    (event : RegistrationEvent name key world error value) ->
    FiniteRegistrationMatchingPlan renaming pendingLeft (event :: pendingRight) ->
    FiniteRegistrationMatchingPlan renaming pendingLeft pendingRight
  FiniteRegistrationMatchingMatchLeft :
    (leftEvent : RegistrationEvent name key world error value) ->
    (rightPrefix : List (RegistrationEvent name key world error value)) ->
    (rightEvent : RegistrationEvent name key world error value) ->
    (rightSuffix : List (RegistrationEvent name key world error value)) ->
    RegistrationEventMatch renaming leftEvent rightEvent ->
    FiniteRegistrationMatchingPlan renaming pendingLeft
      (rightPrefix ++ rightSuffix) ->
    FiniteRegistrationMatchingPlan renaming pendingLeft
      (rightPrefix ++ (rightEvent :: rightSuffix))
  FiniteRegistrationMatchingMatchRight :
    (rightEvent : RegistrationEvent name key world error value) ->
    (leftPrefix : List (RegistrationEvent name key world error value)) ->
    (leftEvent : RegistrationEvent name key world error value) ->
    (leftSuffix : List (RegistrationEvent name key world error value)) ->
    RegistrationEventMatch renaming leftEvent rightEvent ->
    FiniteRegistrationMatchingPlan renaming
      (leftPrefix ++ leftSuffix) pendingRight ->
    FiniteRegistrationMatchingPlan renaming
      (leftPrefix ++ (leftEvent :: leftSuffix)) pendingRight

0 finiteRegistrationMatchingPlan :
  RegistrationTraceCorrespondence nameEq renaming
    leftOrdinal leftIndex left leftResultIndex
    rightOrdinal rightIndex right rightResultIndex pendingLeft pendingRight ->
  FiniteRegistrationMatchingPlan renaming pendingLeft pendingRight
finiteRegistrationMatchingPlan RegistrationCorrespondenceEnd =
  FiniteRegistrationMatchingEnd
finiteRegistrationMatchingPlan
  (SkipLeftNonRegistration _ _ _ _ _ correspondence) =
    finiteRegistrationMatchingPlan correspondence
finiteRegistrationMatchingPlan
  (SkipRightNonRegistration _ _ _ _ _ correspondence) =
    finiteRegistrationMatchingPlan correspondence
finiteRegistrationMatchingPlan
  (DiscardLeftDeletedRegistration _ _ _ _ correspondence) =
    finiteRegistrationMatchingPlan correspondence
finiteRegistrationMatchingPlan
  (DiscardRightDeletedRegistration _ _ _ _ correspondence) =
    finiteRegistrationMatchingPlan correspondence
finiteRegistrationMatchingPlan {leftOrdinal} {leftIndex}
  (QueueLeftGeneratedRegistration {child} {parent} {component}
    _ _ _ _ correspondence) =
      FiniteRegistrationMatchingQueueLeft
        (registrationEventAt @{nameEq} leftOrdinal leftIndex child parent
          component)
        (finiteRegistrationMatchingPlan correspondence)
finiteRegistrationMatchingPlan {rightOrdinal} {rightIndex}
  (QueueRightGeneratedRegistration {child} {parent} {component}
    _ _ _ _ correspondence) =
      FiniteRegistrationMatchingQueueRight
        (registrationEventAt @{nameEq} rightOrdinal rightIndex child parent
          component)
        (finiteRegistrationMatchingPlan correspondence)
finiteRegistrationMatchingPlan {leftOrdinal} {leftIndex}
  (MatchLeftWithPendingRight {child} {parent} {component}
    _ _ _ _ rightPrefix rightEvent rightSuffix matched correspondence) =
      FiniteRegistrationMatchingMatchLeft
        (registrationEventAt @{nameEq} leftOrdinal leftIndex child parent
          component)
        rightPrefix rightEvent rightSuffix matched
        (finiteRegistrationMatchingPlan correspondence)
finiteRegistrationMatchingPlan {rightOrdinal} {rightIndex}
  (MatchRightWithPendingLeft {child} {parent} {component}
    _ _ _ _ leftPrefix leftEvent leftSuffix matched correspondence) =
      FiniteRegistrationMatchingMatchRight
        (registrationEventAt @{nameEq} rightOrdinal rightIndex child parent
          component)
        leftPrefix leftEvent leftSuffix matched
        (finiteRegistrationMatchingPlan correspondence)

0 matchingPlanLeftEvents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {renaming : RegistrationGenerationBijection name} ->
  {pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)} ->
  FiniteRegistrationMatchingPlan renaming pendingLeft pendingRight ->
  List (RegistrationEvent name key world error value)
matchingPlanLeftEvents FiniteRegistrationMatchingEnd = []
matchingPlanLeftEvents (FiniteRegistrationMatchingQueueLeft event later) =
  event :: matchingPlanLeftEvents later
matchingPlanLeftEvents (FiniteRegistrationMatchingQueueRight event later) =
  matchingPlanLeftEvents later
matchingPlanLeftEvents
  (FiniteRegistrationMatchingMatchLeft leftEvent _ _ _ _ later) =
    leftEvent :: matchingPlanLeftEvents later
matchingPlanLeftEvents
  (FiniteRegistrationMatchingMatchRight _ _ _ _ _ later) =
    matchingPlanLeftEvents later

0 matchingPlanRightEvents :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {renaming : RegistrationGenerationBijection name} ->
  {pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)} ->
  FiniteRegistrationMatchingPlan renaming pendingLeft pendingRight ->
  List (RegistrationEvent name key world error value)
matchingPlanRightEvents FiniteRegistrationMatchingEnd = []
matchingPlanRightEvents (FiniteRegistrationMatchingQueueLeft event later) =
  matchingPlanRightEvents later
matchingPlanRightEvents (FiniteRegistrationMatchingQueueRight event later) =
  event :: matchingPlanRightEvents later
matchingPlanRightEvents
  (FiniteRegistrationMatchingMatchLeft _ _ _ _ _ later) =
    matchingPlanRightEvents later
matchingPlanRightEvents
  (FiniteRegistrationMatchingMatchRight rightEvent _ _ _ _ later) =
    rightEvent :: matchingPlanRightEvents later

0 acceptedFiniteRegistrationMatchingPlan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {renaming : RegistrationGenerationBijection name} ->
  {leftFirst, leftFinal, rightFirst, rightFinal :
    SystemState name key value world error} ->
  {leftTrace : Transitions leftFirst leftFinal} ->
  {rightTrace : Transitions rightFirst rightFinal} ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming
    leftTrace rightTrace) ->
  FiniteRegistrationMatchingPlan {key = key} {value = value} {world = world}
    {error = error} renaming [] []
acceptedFiniteRegistrationMatchingPlan registrations =
  finiteRegistrationMatchingPlan (generationTraceCorrespondence registrations)

||| Structural event folds avoid relying on reduction of nested dependent
||| projections.  Both folds expose the exact event list while retaining the
||| producer-built plan/scan value that authorized each event.
data MatchingPlanEventFold :
  {renaming : RegistrationGenerationBijection name} ->
  {pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)} ->
  FiniteRegistrationMatchingPlan renaming pendingLeft pendingRight ->
  List (RegistrationEvent name key world error value) ->
  List (RegistrationEvent name key world error value) -> Type where
  MatchingPlanEventFoldEnd :
    MatchingPlanEventFold FiniteRegistrationMatchingEnd [] []
  MatchingPlanEventFoldQueueLeft :
    (event : RegistrationEvent name key world error value) ->
    {pendingLeft, pendingRight :
      List (RegistrationEvent name key world error value)} ->
    {later : FiniteRegistrationMatchingPlan renaming
      (event :: pendingLeft) pendingRight} ->
    MatchingPlanEventFold later leftEvents rightEvents ->
    MatchingPlanEventFold
      (FiniteRegistrationMatchingQueueLeft event later)
      (event :: leftEvents) rightEvents
  MatchingPlanEventFoldQueueRight :
    (event : RegistrationEvent name key world error value) ->
    {pendingLeft, pendingRight :
      List (RegistrationEvent name key world error value)} ->
    {later : FiniteRegistrationMatchingPlan renaming pendingLeft
      (event :: pendingRight)} ->
    MatchingPlanEventFold later leftEvents rightEvents ->
    MatchingPlanEventFold
      (FiniteRegistrationMatchingQueueRight event later)
      leftEvents (event :: rightEvents)
  MatchingPlanEventFoldMatchLeft :
    (leftEvent : RegistrationEvent name key world error value) ->
    (rightPrefix : List (RegistrationEvent name key world error value)) ->
    (rightEvent : RegistrationEvent name key world error value) ->
    (rightSuffix : List (RegistrationEvent name key world error value)) ->
    (matched : RegistrationEventMatch renaming leftEvent rightEvent) ->
    {pendingLeft : List (RegistrationEvent name key world error value)} ->
    {later : FiniteRegistrationMatchingPlan renaming pendingLeft
      (rightPrefix ++ rightSuffix)} ->
    MatchingPlanEventFold later leftEvents rightEvents ->
    MatchingPlanEventFold
      (FiniteRegistrationMatchingMatchLeft leftEvent rightPrefix rightEvent
        rightSuffix matched later)
      (leftEvent :: leftEvents) rightEvents
  MatchingPlanEventFoldMatchRight :
    (rightEvent : RegistrationEvent name key world error value) ->
    (leftPrefix : List (RegistrationEvent name key world error value)) ->
    (leftEvent : RegistrationEvent name key world error value) ->
    (leftSuffix : List (RegistrationEvent name key world error value)) ->
    (matched : RegistrationEventMatch renaming leftEvent rightEvent) ->
    {pendingRight : List (RegistrationEvent name key world error value)} ->
    {later : FiniteRegistrationMatchingPlan renaming
      (leftPrefix ++ leftSuffix) pendingRight} ->
    MatchingPlanEventFold later leftEvents rightEvents ->
    MatchingPlanEventFold
      (FiniteRegistrationMatchingMatchRight rightEvent leftPrefix leftEvent
        leftSuffix matched later)
      leftEvents (rightEvent :: rightEvents)

data RegistrationSideEventFold :
  {nameEq : DecEq name} ->
  {ordinal : Nat} -> {index : RegistrationIndexState name} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  {finalIndex : RegistrationIndexState name} ->
  RegistrationSideScan nameEq ordinal index trace finalIndex ->
  List (RegistrationEvent name key world error value) -> Type where
  RegistrationSideEventFoldEnd :
    RegistrationSideEventFold RegistrationSideScanEnd []
  RegistrationSideEventFoldNonRegistration :
    {ordinal : Nat} ->
    {index, finalIndex : RegistrationIndexState name} ->
    {events : List (RegistrationEvent name key world error value)} ->
    (action : Action name key value world error) ->
    (transition : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    (actionExact : transitionAction transition = action) ->
    (notRegistration : isGeneratedRegistrationAction action = False) ->
    {later : RegistrationSideScan nameEq (S ordinal)
      (advanceRegistrationIndex @{nameEq} ordinal action index)
      rest finalIndex} ->
    RegistrationSideEventFold later events ->
    RegistrationSideEventFold
      (RegistrationSideScanNonRegistration {ordinal = ordinal} {index = index}
        action transition rest actionExact notRegistration later) events
  RegistrationSideEventFoldDeleted :
    {ordinal : Nat} ->
    {index, finalIndex : RegistrationIndexState name} ->
    {child, parent : name} ->
    {component : Component key value world error} ->
    {events : List (RegistrationEvent name key world error value)} ->
    (transition : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    (actionExact : transitionAction transition =
      OInsert child (ChildOf parent) component) ->
    (deleted : DeletedClosingRegistration
      (registrationEventAt @{nameEq} ordinal index child parent component)
      rest) ->
    {later : RegistrationSideScan nameEq (S ordinal)
      (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component
        index) rest finalIndex} ->
    RegistrationSideEventFold later events ->
    RegistrationSideEventFold
      (RegistrationSideScanDeleted {ordinal = ordinal} {index = index}
        transition rest actionExact deleted later)
      events
  RegistrationSideEventFoldSurviving :
    {ordinal : Nat} ->
    {index, finalIndex : RegistrationIndexState name} ->
    {child, parent : name} ->
    {component : Component key value world error} ->
    {events : List (RegistrationEvent name key world error value)} ->
    (transition : Transition first middle) ->
    (rest : Transitions middle finalState) ->
    (actionExact : transitionAction transition =
      OInsert child (ChildOf parent) component) ->
    (surviving : SurvivingRegistration
      (registrationEventAt @{nameEq} ordinal index child parent component)
      rest) ->
    {later : RegistrationSideScan nameEq (S ordinal)
      (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent
        component index) rest finalIndex} ->
    RegistrationSideEventFold later events ->
    RegistrationSideEventFold
      (RegistrationSideScanSurviving {ordinal = ordinal} {index = index}
        transition rest actionExact surviving later)
      (registrationEventAt @{nameEq} ordinal index child parent component ::
        events)

||| A simultaneous standalone projection.  The same event-list values index
||| both the pending plan fold and the exact side scanner folds, so downstream
||| composition does not need nested equality rewriting.
record AlignedFiniteRegistrationProjection
  (nameEq : DecEq name) (renaming : RegistrationGenerationBijection name)
  (leftOrdinal : Nat) (leftIndex : RegistrationIndexState name)
  {leftFirst, leftFinal : SystemState name key value world error}
  (left : Transitions leftFirst leftFinal)
  (leftResultIndex : RegistrationIndexState name)
  (rightOrdinal : Nat) (rightIndex : RegistrationIndexState name)
  {rightFirst, rightFinal : SystemState name key value world error}
  (right : Transitions rightFirst rightFinal)
  (rightResultIndex : RegistrationIndexState name)
  (pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)) where
  constructor MkAlignedFiniteRegistrationProjection
  alignedMatchingPlan : FiniteRegistrationMatchingPlan renaming pendingLeft
    pendingRight
  alignedLeftScan : RegistrationSideScan nameEq leftOrdinal leftIndex left
    leftResultIndex
  alignedRightScan : RegistrationSideScan nameEq rightOrdinal rightIndex right
    rightResultIndex
  alignedLeftEvents : List (RegistrationEvent name key world error value)
  alignedRightEvents : List (RegistrationEvent name key world error value)
  0 alignedMatchingFold : MatchingPlanEventFold alignedMatchingPlan
    alignedLeftEvents alignedRightEvents
  0 alignedLeftFold : RegistrationSideEventFold alignedLeftScan alignedLeftEvents
  0 alignedRightFold : RegistrationSideEventFold alignedRightScan
    alignedRightEvents

0 alignFiniteRegistrationProjection :
  RegistrationTraceCorrespondence nameEq renaming
    leftOrdinal leftIndex left leftResultIndex
    rightOrdinal rightIndex right rightResultIndex pendingLeft pendingRight ->
  AlignedFiniteRegistrationProjection nameEq renaming leftOrdinal leftIndex left
    leftResultIndex rightOrdinal rightIndex right rightResultIndex pendingLeft
    pendingRight
alignFiniteRegistrationProjection RegistrationCorrespondenceEnd =
  MkAlignedFiniteRegistrationProjection
    FiniteRegistrationMatchingEnd RegistrationSideScanEnd
    RegistrationSideScanEnd [] [] MatchingPlanEventFoldEnd
    RegistrationSideEventFoldEnd RegistrationSideEventFoldEnd
alignFiniteRegistrationProjection
  (SkipLeftNonRegistration action transition rest actionExact notRegistration
    correspondence) =
      case alignFiniteRegistrationProjection correspondence of
        MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents
          rightEvents planFold leftFold rightFold =>
            MkAlignedFiniteRegistrationProjection plan
              (RegistrationSideScanNonRegistration action transition rest
                actionExact notRegistration leftScan)
              rightScan leftEvents rightEvents planFold
              (RegistrationSideEventFoldNonRegistration action transition rest
                actionExact notRegistration leftFold)
              rightFold
alignFiniteRegistrationProjection
  (SkipRightNonRegistration action transition rest actionExact notRegistration
    correspondence) =
      case alignFiniteRegistrationProjection correspondence of
        MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents
          rightEvents planFold leftFold rightFold =>
            MkAlignedFiniteRegistrationProjection plan leftScan
              (RegistrationSideScanNonRegistration action transition rest
                actionExact notRegistration rightScan)
              leftEvents rightEvents planFold leftFold
              (RegistrationSideEventFoldNonRegistration action transition rest
                actionExact notRegistration rightFold)
alignFiniteRegistrationProjection
  (DiscardLeftDeletedRegistration transition rest actionExact deleted
    correspondence) =
      case alignFiniteRegistrationProjection correspondence of
        MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents
          rightEvents planFold leftFold rightFold =>
            MkAlignedFiniteRegistrationProjection plan
              (RegistrationSideScanDeleted transition rest actionExact deleted
                leftScan)
              rightScan leftEvents rightEvents planFold
              (RegistrationSideEventFoldDeleted transition rest actionExact
                deleted leftFold)
              rightFold
alignFiniteRegistrationProjection
  (DiscardRightDeletedRegistration transition rest actionExact deleted
    correspondence) =
      case alignFiniteRegistrationProjection correspondence of
        MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents
          rightEvents planFold leftFold rightFold =>
            MkAlignedFiniteRegistrationProjection plan leftScan
              (RegistrationSideScanDeleted transition rest actionExact deleted
                rightScan)
              leftEvents rightEvents planFold leftFold
              (RegistrationSideEventFoldDeleted transition rest actionExact
                deleted rightFold)
alignFiniteRegistrationProjection {leftOrdinal} {leftIndex}
  (QueueLeftGeneratedRegistration {child} {parent} {component}
    transition rest actionExact surviving correspondence) =
      case alignFiniteRegistrationProjection correspondence of
        MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents
          rightEvents planFold leftFold rightFold =>
            MkAlignedFiniteRegistrationProjection
              (FiniteRegistrationMatchingQueueLeft
                (registrationEventAt @{nameEq} leftOrdinal leftIndex child parent
                  component) plan)
              (RegistrationSideScanSurviving transition rest actionExact
                surviving leftScan)
              rightScan
              (registrationEventAt @{nameEq} leftOrdinal leftIndex child parent
                component :: leftEvents)
              rightEvents
              (MatchingPlanEventFoldQueueLeft
                (registrationEventAt @{nameEq} leftOrdinal leftIndex child parent
                  component) planFold)
              (RegistrationSideEventFoldSurviving transition rest actionExact
                surviving leftFold)
              rightFold
alignFiniteRegistrationProjection {rightOrdinal} {rightIndex}
  (QueueRightGeneratedRegistration {child} {parent} {component}
    transition rest actionExact surviving correspondence) =
      case alignFiniteRegistrationProjection correspondence of
        MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents
          rightEvents planFold leftFold rightFold =>
            MkAlignedFiniteRegistrationProjection
              (FiniteRegistrationMatchingQueueRight
                (registrationEventAt @{nameEq} rightOrdinal rightIndex child
                  parent component) plan)
              leftScan
              (RegistrationSideScanSurviving transition rest actionExact
                surviving rightScan)
              leftEvents
              (registrationEventAt @{nameEq} rightOrdinal rightIndex child parent
                component :: rightEvents)
              (MatchingPlanEventFoldQueueRight
                (registrationEventAt @{nameEq} rightOrdinal rightIndex child
                  parent component) planFold)
              leftFold
              (RegistrationSideEventFoldSurviving transition rest actionExact
                surviving rightFold)
alignFiniteRegistrationProjection {leftOrdinal} {leftIndex}
  (MatchLeftWithPendingRight {child} {parent} {component}
    transition rest actionExact surviving rightPrefix rightEvent rightSuffix
    matched correspondence) =
      case alignFiniteRegistrationProjection correspondence of
        MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents
          rightEvents planFold leftFold rightFold =>
            MkAlignedFiniteRegistrationProjection
              (FiniteRegistrationMatchingMatchLeft
                (registrationEventAt @{nameEq} leftOrdinal leftIndex child parent
                  component)
                rightPrefix rightEvent rightSuffix matched plan)
              (RegistrationSideScanSurviving transition rest actionExact
                surviving leftScan)
              rightScan
              (registrationEventAt @{nameEq} leftOrdinal leftIndex child parent
                component :: leftEvents)
              rightEvents
              (MatchingPlanEventFoldMatchLeft
                (registrationEventAt @{nameEq} leftOrdinal leftIndex child parent
                  component)
                rightPrefix rightEvent rightSuffix matched planFold)
              (RegistrationSideEventFoldSurviving transition rest actionExact
                surviving leftFold)
              rightFold
alignFiniteRegistrationProjection {rightOrdinal} {rightIndex}
  (MatchRightWithPendingLeft {child} {parent} {component}
    transition rest actionExact surviving leftPrefix leftEvent leftSuffix
    matched correspondence) =
      case alignFiniteRegistrationProjection correspondence of
        MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents
          rightEvents planFold leftFold rightFold =>
            MkAlignedFiniteRegistrationProjection
              (FiniteRegistrationMatchingMatchRight
                (registrationEventAt @{nameEq} rightOrdinal rightIndex child
                  parent component)
                leftPrefix leftEvent leftSuffix matched plan)
              leftScan
              (RegistrationSideScanSurviving transition rest actionExact
                surviving rightScan)
              leftEvents
              (registrationEventAt @{nameEq} rightOrdinal rightIndex child parent
                component :: rightEvents)
              (MatchingPlanEventFoldMatchRight
                (registrationEventAt @{nameEq} rightOrdinal rightIndex child
                  parent component)
                leftPrefix leftEvent leftSuffix matched planFold)
              leftFold
              (RegistrationSideEventFoldSurviving transition rest actionExact
                surviving rightFold)

||| Pending lists are newest-first.  `pendingChronology pending future` restores
||| their occurrence order before the not-yet-scanned future, and reduces
||| definitionally across queue constructors.
pendingChronology : List a -> List a -> List a
pendingChronology [] future = future
pendingChronology (event :: pending) future =
  pendingChronology pending (event :: future)

data RemoveListOccurrence : a -> List a -> List a -> Type where
  RemoveListHere : RemoveListOccurrence event (event :: rest) rest
  RemoveListThere : RemoveListOccurrence event events remainder ->
    RemoveListOccurrence event (other :: events) (other :: remainder)

0 appendNilRightLocal : (items : List a) -> items ++ [] = items
appendNilRightLocal [] = Refl
appendNilRightLocal (item :: items) =
  cong (item ::) (appendNilRightLocal items)

0 appendAssociativeLocal :
  (left, middle, right : List a) ->
  (left ++ middle) ++ right = left ++ (middle ++ right)
appendAssociativeLocal [] middle right = Refl
appendAssociativeLocal (item :: left) middle right =
  cong (item ::) (appendAssociativeLocal left middle right)

record ReversedRemovalDecomposition
  (selected : event) (source, remainder : List event) where
  constructor MkReversedRemovalDecomposition
  reversedPrefix : List event
  reversedSuffix : List event
  0 reversedSourceSplit : reverse source =
    reversedPrefix ++ (selected :: reversedSuffix)
  0 reversedRemainderSplit : reverse remainder =
    reversedPrefix ++ reversedSuffix

0 reverseRemovalDecomposition :
  RemoveListOccurrence selected source remainder ->
  ReversedRemovalDecomposition selected source remainder
reverseRemovalDecomposition {remainder = rest} RemoveListHere =
  MkReversedRemovalDecomposition (reverse rest) []
    (sym (revAppend [selected] rest))
    (sym (appendNilRightLocal (reverse rest)))
reverseRemovalDecomposition {source = other :: sourceTail}
  {remainder = other :: remainderTail} (RemoveListThere later) =
    case reverseRemovalDecomposition later of
      MkReversedRemovalDecomposition before after sourceSplit remainderSplit =>
        MkReversedRemovalDecomposition before (after ++ [other])
          (trans (sym (revAppend [other] sourceTail))
            (trans (cong (++ [other]) sourceSplit)
              (appendAssociativeLocal before (selected :: after) [other])))
          (trans (sym (revAppend [other] remainderTail))
            (trans (cong (++ [other]) remainderSplit)
              (appendAssociativeLocal before after [other])))

0 reversePendingChronology :
  (pending, future : List event) ->
  reverse (pendingChronology pending future) = reverse future ++ pending
reversePendingChronology [] future =
  sym (appendNilRightLocal (reverse future))
reversePendingChronology (queued :: pending) future =
  trans (reversePendingChronology pending (queued :: future))
    (trans
      (cong (++ pending) (sym (revAppend [queued] future)))
      (appendAssociativeLocal (reverse future) [queued] pending))

record PendingRemovalDecomposition
  (selected : event) (pending, chronologicalRemainder : List event) where
  constructor MkPendingRemovalDecomposition
  pendingPrefix : List event
  pendingSuffix : List event
  0 pendingSourceSplit : pending =
    pendingPrefix ++ (selected :: pendingSuffix)
  0 pendingRemainderSplit : reverse chronologicalRemainder =
    pendingPrefix ++ pendingSuffix

0 pendingRemovalDecomposition :
  RemoveListOccurrence selected (pendingChronology pending [])
    chronologicalRemainder ->
  PendingRemovalDecomposition selected pending chronologicalRemainder
pendingRemovalDecomposition removal =
  case reverseRemovalDecomposition removal of
    MkReversedRemovalDecomposition before after sourceSplit remainderSplit =>
      MkPendingRemovalDecomposition before after
        (trans (sym (reversePendingChronology pending [])) sourceSplit)
        remainderSplit

0 removeAfterPrefix :
  {eventType : Type} ->
  (before : List eventType) -> (selected : eventType) ->
  {future : List eventType} ->
  RemoveListOccurrence selected (before ++ (selected :: future))
    (before ++ future)
removeAfterPrefix [] selected = RemoveListHere
removeAfterPrefix (event :: before) selected =
  RemoveListThere (removeAfterPrefix before selected)

0 removeChronologyFutureAfter :
  {eventType : Type} ->
  (pending, before : List eventType) -> (selected : eventType) ->
  {future : List eventType} ->
  RemoveListOccurrence selected
    (pendingChronology pending (before ++ (selected :: future)))
    (pendingChronology pending (before ++ future))
removeChronologyFutureAfter [] before selected =
  removeAfterPrefix before selected
removeChronologyFutureAfter (event :: pending) before selected =
  removeChronologyFutureAfter pending (event :: before) selected

0 removeChronologyFutureHead :
  {eventType : Type} ->
  (pending : List eventType) -> (selected : eventType) ->
  {future : List eventType} ->
  RemoveListOccurrence selected
    (pendingChronology pending (selected :: future))
    (pendingChronology pending future)
removeChronologyFutureHead pending selected =
  removeChronologyFutureAfter pending [] selected

0 queuedEventRemoval :
  {eventType : Type} ->
  (before : List eventType) -> (selected : eventType) ->
  (suffix : List eventType) ->
  {future : List eventType} ->
  RemoveListOccurrence selected
    (pendingChronology (before ++ (selected :: suffix)) future)
    (pendingChronology (before ++ suffix) future)
queuedEventRemoval [] selected suffix =
  removeChronologyFutureHead suffix selected
queuedEventRemoval (event :: before) selected suffix =
  queuedEventRemoval before selected suffix

||| An occurrence-authenticated perfect matching.  Each step removes the exact
||| left and right occurrences justified by one scanner-produced event match.
data RegistrationPairing :
  (renaming : RegistrationGenerationBijection name) ->
  List (RegistrationEvent name key world error value) ->
  List (RegistrationEvent name key world error value) -> Type where
  RegistrationPairingEnd : RegistrationPairing renaming [] []
  RegistrationPairingStep :
    {leftEvent, rightEvent : RegistrationEvent name key world error value} ->
    {leftEvents, leftRemainder, rightEvents, rightRemainder :
      List (RegistrationEvent name key world error value)} ->
    RegistrationEventMatch renaming leftEvent rightEvent ->
    RemoveListOccurrence leftEvent leftEvents leftRemainder ->
    RemoveListOccurrence rightEvent rightEvents rightRemainder ->
    RegistrationPairing renaming leftRemainder rightRemainder ->
    RegistrationPairing renaming leftEvents rightEvents

||| Normalize pending-list execution into an occurrence-removal pairing. Queue
||| steps disappear definitionally; match steps become exact paired removals.
0 matchingPlanPairing :
  {pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)} ->
  {plan : FiniteRegistrationMatchingPlan renaming pendingLeft pendingRight} ->
  {leftEvents, rightEvents :
    List (RegistrationEvent name key world error value)} ->
  MatchingPlanEventFold plan leftEvents rightEvents ->
  RegistrationPairing renaming
    (pendingChronology pendingLeft leftEvents)
    (pendingChronology pendingRight rightEvents)
matchingPlanPairing MatchingPlanEventFoldEnd = RegistrationPairingEnd
matchingPlanPairing
  (MatchingPlanEventFoldQueueLeft event laterFold) =
    matchingPlanPairing laterFold
matchingPlanPairing
  (MatchingPlanEventFoldQueueRight event laterFold) =
    matchingPlanPairing laterFold
matchingPlanPairing {pendingLeft}
  (MatchingPlanEventFoldMatchLeft leftEvent rightPrefix rightEvent rightSuffix
    matched laterFold) =
      RegistrationPairingStep matched
        (removeChronologyFutureHead pendingLeft leftEvent)
        (queuedEventRemoval rightPrefix rightEvent rightSuffix)
        (matchingPlanPairing laterFold)
matchingPlanPairing {pendingRight}
  (MatchingPlanEventFoldMatchRight rightEvent leftPrefix leftEvent leftSuffix
    matched laterFold) =
      RegistrationPairingStep matched
        (queuedEventRemoval leftPrefix leftEvent leftSuffix)
        (removeChronologyFutureHead pendingRight rightEvent)
        (matchingPlanPairing laterFold)

0 registrationSideEventFoldExact :
  {scan : RegistrationSideScan nameEq ordinal index trace finalIndex} ->
  {events : List (RegistrationEvent name key world error value)} ->
  RegistrationSideEventFold scan events ->
  events = registrationSideSurvivingEvents scan
registrationSideEventFoldExact RegistrationSideEventFoldEnd = Refl
registrationSideEventFoldExact
  (RegistrationSideEventFoldNonRegistration _ _ _ _ _ laterFold) =
    case registrationSideEventFoldExact laterFold of Refl => Refl
registrationSideEventFoldExact
  (RegistrationSideEventFoldDeleted _ _ _ _ laterFold) =
    case registrationSideEventFoldExact laterFold of Refl => Refl
registrationSideEventFoldExact
  (RegistrationSideEventFoldSurviving _ _ _ _ laterFold) =
    case registrationSideEventFoldExact laterFold of Refl => Refl

0 alignedSideFoldEventsSame :
  {leftScan : RegistrationSideScan nameEq ordinal index trace leftResultIndex} ->
  {rightScan : RegistrationSideScan nameEq ordinal index trace
    rightResultIndex} ->
  {leftEvents, rightEvents :
    List (RegistrationEvent name key world error value)} ->
  RegistrationSideEventFold leftScan leftEvents ->
  RegistrationSideEventFold rightScan rightEvents ->
  leftEvents = rightEvents
alignedSideFoldEventsSame leftFold rightFold =
  trans (registrationSideEventFoldExact leftFold)
    (trans (registrationSideSurvivingEventsUnique _ _)
      (sym (registrationSideEventFoldExact rightFold)))

0 compareListRemovals :
  (first : RemoveListOccurrence firstEvent source firstRemainder) ->
  (second : RemoveListOccurrence secondEvent source secondRemainder) ->
  Either
    (firstEvent = secondEvent, firstRemainder = secondRemainder)
    (commonRemainder : List event **
      (RemoveListOccurrence secondEvent firstRemainder commonRemainder,
       RemoveListOccurrence firstEvent secondRemainder commonRemainder))
compareListRemovals RemoveListHere RemoveListHere = Left (Refl, Refl)
compareListRemovals RemoveListHere (RemoveListThere second) =
  Right (_ ** (second, RemoveListHere))
compareListRemovals (RemoveListThere first) RemoveListHere =
  Right (_ ** (RemoveListHere, first))
compareListRemovals {source = other :: sourceTail}
  (RemoveListThere first) (RemoveListThere second) =
  case compareListRemovals first second of
    Left (eventSame, remainderSame) =>
      Left (eventSame, cong (other ::) remainderSame)
    Right (common ** (secondAfterFirst, firstAfterSecond)) =>
      Right (_ ** (RemoveListThere secondAfterFirst,
        RemoveListThere firstAfterSecond))

0 commuteRemovalAfter :
  RemoveListOccurrence firstEvent source firstRemainder ->
  RemoveListOccurrence secondEvent firstRemainder commonRemainder ->
  (secondRemainder : List event **
    (RemoveListOccurrence secondEvent source secondRemainder,
     RemoveListOccurrence firstEvent secondRemainder commonRemainder))
commuteRemovalAfter RemoveListHere second =
  (_ ** (RemoveListThere second, RemoveListHere))
commuteRemovalAfter (RemoveListThere first) RemoveListHere =
  (_ ** (RemoveListHere, first))
commuteRemovalAfter (RemoveListThere first) (RemoveListThere second) =
  case commuteRemovalAfter first second of
    (secondRemainder ** (secondFromSource, firstFromSecond)) =>
      (_ ** (RemoveListThere secondFromSource,
        RemoveListThere firstFromSecond))

record PairingRightExtraction
  (renaming : RegistrationGenerationBijection name)
  (selectedRight : RegistrationEvent name key world error value)
  (leftEvents, rightEvents, rightRemainder :
    List (RegistrationEvent name key world error value)) where
  constructor MkPairingRightExtraction
  extractedLeftEvent : RegistrationEvent name key world error value
  extractedLeftRemainder :
    List (RegistrationEvent name key world error value)
  0 extractedEventMatch : RegistrationEventMatch renaming extractedLeftEvent
    selectedRight
  0 extractedLeftRemoval : RemoveListOccurrence extractedLeftEvent leftEvents
    extractedLeftRemainder
  0 extractedRemainderPairing : RegistrationPairing renaming
    extractedLeftRemainder rightRemainder

0 extractPairingRight :
  RegistrationPairing renaming leftEvents rightEvents ->
  RemoveListOccurrence selectedRight rightEvents rightRemainder ->
  PairingRightExtraction renaming selectedRight leftEvents rightEvents
    rightRemainder
extractPairingRight RegistrationPairingEnd removal impossible
extractPairingRight
  (RegistrationPairingStep matched leftRemoval rightRemoval laterPairing)
  selectedRemoval =
    case compareListRemovals rightRemoval selectedRemoval of
      Left (eventSame, remainderSame) =>
        case eventSame of
          Refl => case remainderSame of
            Refl => MkPairingRightExtraction _ _ matched leftRemoval laterPairing
      Right (common ** (selectedAfterRight, rightAfterSelected)) =>
        case extractPairingRight laterPairing selectedAfterRight of
          MkPairingRightExtraction selectedLeft selectedLeftRemainder
            selectedMatch selectedLeftAfterRight selectedLaterPairing =>
              case commuteRemovalAfter leftRemoval selectedLeftAfterRight of
                (leftAfterSelected **
                  (selectedFromLeft, rightFromLeftAfterSelected)) =>
                    MkPairingRightExtraction selectedLeft leftAfterSelected
                      selectedMatch selectedFromLeft
                      (RegistrationPairingStep matched
                        rightFromLeftAfterSelected rightAfterSelected
                        selectedLaterPairing)

0 pairingRightEmptyForcesLeftEmpty :
  RegistrationPairing renaming leftEvents [] -> leftEvents = []
pairingRightEmptyForcesLeftEmpty RegistrationPairingEnd = Refl
pairingRightEmptyForcesLeftEmpty
  (RegistrationPairingStep matched leftRemoval rightRemoval later) impossible

0 composeRegistrationPairings :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftEvents, middleEvents, rightEvents :
    List (RegistrationEvent name key world error value)} ->
  (leftRenaming, rightRenaming : RegistrationGenerationBijection name) ->
  RegistrationPairing leftRenaming leftEvents middleEvents ->
  RegistrationPairing rightRenaming middleEvents rightEvents ->
  RegistrationPairing
    (composeGenerationBijection leftRenaming rightRenaming)
    leftEvents rightEvents
composeRegistrationPairings leftRenaming rightRenaming leftPairing
  RegistrationPairingEnd =
    case pairingRightEmptyForcesLeftEmpty leftPairing of
      Refl => RegistrationPairingEnd
composeRegistrationPairings leftRenaming rightRenaming leftPairing
  (RegistrationPairingStep middleRightMatch middleRemoval rightRemoval
    rightLater) =
      case extractPairingRight leftPairing middleRemoval of
        MkPairingRightExtraction leftEvent leftRemainder leftMiddleMatch
          leftRemoval leftLater =>
            RegistrationPairingStep
              (composeRegistrationEventMatch leftRenaming rightRenaming
                leftMiddleMatch middleRightMatch)
              leftRemoval rightRemoval
              (composeRegistrationPairings leftRenaming rightRenaming leftLater
                rightLater)

||| Checked synchronization capital for the shared middle trace of two scanner
||| correspondences.  The asynchronous interleavings may differ, but their
||| side projections make exactly the same surviving/deleted decision and
||| therefore compute the same full registration index.
record SharedMiddleRegistrationSynchronization
  (nameEq : DecEq name)
  {initial, leftFinal, middleFinal, rightFinal :
    SystemState name key value world error}
  (leftTrace : Transitions initial leftFinal)
  (middleTrace : Transitions initial middleFinal)
  (rightTrace : Transitions initial rightFinal)
  (leftRenaming, rightRenaming : RegistrationGenerationBijection name)
  (leftRegistrations : RegistrationCorrespondenceByGeneration nameEq
    leftRenaming leftTrace middleTrace)
  (rightRegistrations : RegistrationCorrespondenceByGeneration nameEq
    rightRenaming middleTrace rightTrace) where
  constructor MkSharedMiddleRegistrationSynchronization
  middleAsRightScan : RegistrationSideScan nameEq 0
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex)
    middleTrace (rightFinalIndex leftRegistrations)
  middleAsLeftScan : RegistrationSideScan nameEq 0
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex)
    middleTrace (leftFinalIndex rightRegistrations)
  0 sharedMiddleFinalIndex : rightFinalIndex leftRegistrations =
    leftFinalIndex rightRegistrations

0 synchronizeMiddleRegistrationScanners :
  (leftRegistrations : RegistrationCorrespondenceByGeneration nameEq
    leftRenaming leftTrace middleTrace) ->
  (rightRegistrations : RegistrationCorrespondenceByGeneration nameEq
    rightRenaming middleTrace rightTrace) ->
  SharedMiddleRegistrationSynchronization nameEq leftTrace middleTrace
    rightTrace leftRenaming rightRenaming leftRegistrations rightRegistrations
synchronizeMiddleRegistrationScanners leftRegistrations rightRegistrations =
  let leftScan = rightRegistrationSideScan
        (generationTraceCorrespondence leftRegistrations)
      rightScan = leftRegistrationSideScan
        (generationTraceCorrespondence rightRegistrations)
  in MkSharedMiddleRegistrationSynchronization leftScan rightScan
    (registrationSideScanFinalIndexUnique leftScan rightScan)

0 sharedMiddleSurvivingEventsSame :
  (synchronization : SharedMiddleRegistrationSynchronization nameEq leftTrace
    middleTrace rightTrace leftRenaming rightRenaming leftRegistrations
    rightRegistrations) ->
  registrationSideSurvivingEvents (middleAsRightScan synchronization) =
    registrationSideSurvivingEvents (middleAsLeftScan synchronization)
sharedMiddleSurvivingEventsSame synchronization =
  registrationSideSurvivingEventsUnique (middleAsRightScan synchronization)
    (middleAsLeftScan synchronization)

0 sharedMiddleLiveGenerationsSame :
  (synchronization : SharedMiddleRegistrationSynchronization nameEq leftTrace
    middleTrace rightTrace leftRenaming rightRenaming leftRegistrations
    rightRegistrations) ->
  rightFinalGenerations leftRegistrations =
    leftFinalGenerations rightRegistrations
sharedMiddleLiveGenerationsSame synchronization =
  cong indexedLiveGenerations (sharedMiddleFinalIndex synchronization)

0 sharedMiddleDeletedGenerationsSame :
  (synchronization : SharedMiddleRegistrationSynchronization nameEq leftTrace
    middleTrace rightTrace leftRenaming rightRenaming leftRegistrations
    rightRegistrations) ->
  rightDeletedGenerations leftRegistrations =
    leftDeletedGenerations rightRegistrations
sharedMiddleDeletedGenerationsSame synchronization =
  cong indexedDeletedGenerations (sharedMiddleFinalIndex synchronization)

record AcceptedComposedRegistrationPairing
  (nameEq : DecEq name)
  {initial, leftFinal, middleFinal, rightFinal :
    SystemState name key value world error}
  (leftTrace : Transitions initial leftFinal)
  (middleTrace : Transitions initial middleFinal)
  (rightTrace : Transitions initial rightFinal)
  (leftRenaming, rightRenaming : RegistrationGenerationBijection name)
  (leftRegistrations : RegistrationCorrespondenceByGeneration nameEq
    leftRenaming leftTrace middleTrace)
  (rightRegistrations : RegistrationCorrespondenceByGeneration nameEq
    rightRenaming middleTrace rightTrace) where
  constructor MkAcceptedComposedRegistrationPairing
  acceptedLeftProjection : AlignedFiniteRegistrationProjection nameEq
    leftRenaming 0
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex)
    leftTrace (leftFinalIndex leftRegistrations) 0
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex)
    middleTrace (rightFinalIndex leftRegistrations) [] []
  acceptedRightProjection : AlignedFiniteRegistrationProjection nameEq
    rightRenaming 0
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex)
    middleTrace (leftFinalIndex rightRegistrations) 0
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex)
    rightTrace (rightFinalIndex rightRegistrations) [] []
  0 acceptedMiddleEventsSame :
    alignedRightEvents acceptedLeftProjection =
      alignedLeftEvents acceptedRightProjection
  acceptedComposedPairing : RegistrationPairing
    (composeGenerationBijection leftRenaming rightRenaming)
    (alignedLeftEvents acceptedLeftProjection)
    (alignedRightEvents acceptedRightProjection)

0 acceptedComposedRegistrationPairing :
  (leftRegistrations : RegistrationCorrespondenceByGeneration nameEq
    leftRenaming leftTrace middleTrace) ->
  (rightRegistrations : RegistrationCorrespondenceByGeneration nameEq
    rightRenaming middleTrace rightTrace) ->
  AcceptedComposedRegistrationPairing nameEq leftTrace middleTrace rightTrace
    leftRenaming rightRenaming leftRegistrations rightRegistrations
acceptedComposedRegistrationPairing leftRegistrations rightRegistrations =
  case alignFiniteRegistrationProjection
    (generationTraceCorrespondence leftRegistrations) of
    leftProjection@(MkAlignedFiniteRegistrationProjection leftPlan leftScan
      middleScan leftEvents middleEvents leftPlanFold leftScanFold
      middleScanFold) =>
        case alignFiniteRegistrationProjection
          (generationTraceCorrespondence rightRegistrations) of
          rightProjection@(MkAlignedFiniteRegistrationProjection middlePlan
            otherMiddleScan rightScan otherMiddleEvents rightEvents
            rightPlanFold otherMiddleScanFold rightScanFold) =>
              case alignedSideFoldEventsSame middleScanFold
                otherMiddleScanFold of
                Refl => MkAcceptedComposedRegistrationPairing
                  (MkAlignedFiniteRegistrationProjection leftPlan leftScan
                    middleScan leftEvents middleEvents leftPlanFold leftScanFold
                    middleScanFold)
                  (MkAlignedFiniteRegistrationProjection middlePlan
                    otherMiddleScan rightScan middleEvents rightEvents
                    rightPlanFold otherMiddleScanFold rightScanFold)
                  Refl
                  (composeRegistrationPairings leftRenaming rightRenaming
                    (matchingPlanPairing leftPlanFold)
                    (matchingPlanPairing rightPlanFold))

0 pendingChronologyEmptyIsReverse :
  (pending : List event) -> pendingChronology pending [] = reverse pending
pendingChronologyEmptyIsReverse pending =
  trans (sym (reverseInvolutive (pendingChronology pending [])))
    (cong reverse (reversePendingChronology pending []))

0 pendingChronologyFromReversed :
  (chronological, pending : List event) ->
  reverse chronological = pending ->
  pendingChronology pending [] = chronological
pendingChronologyFromReversed chronological pending reversed =
  trans (pendingChronologyEmptyIsReverse pending)
    (trans (cong reverse (sym reversed))
      (reverseInvolutive chronological))

0 pendingChronologyEmptyForcesPendingEmpty :
  (pending : List event) -> pendingChronology pending [] = [] -> pending = []
pendingChronologyEmptyForcesPendingEmpty pending chronologicalEmpty =
  trans (sym (reversePendingChronology pending []))
    (cong reverse chronologicalEmpty)

0 synthesizeRightRegistrationScanner :
  {leftOrdinal : Nat} -> {leftIndex : RegistrationIndexState name} ->
  {pendingLeft : List (RegistrationEvent name key world error value)} ->
  {rightOrdinal : Nat} -> {rightIndex, rightResultIndex :
    RegistrationIndexState name} ->
  {rightFirst, rightFinal : SystemState name key value world error} ->
  {right : Transitions rightFirst rightFinal} ->
  {rightScan : RegistrationSideScan nameEq rightOrdinal rightIndex right
    rightResultIndex} ->
  {rightEvents : List (RegistrationEvent name key world error value)} ->
  RegistrationSideEventFold rightScan rightEvents ->
  RegistrationPairing renaming (pendingChronology pendingLeft []) rightEvents ->
  RegistrationTraceCorrespondence nameEq renaming
    leftOrdinal leftIndex NoTransitions leftIndex
    rightOrdinal rightIndex right rightResultIndex pendingLeft []
synthesizeRightRegistrationScanner {pendingLeft}
  RegistrationSideEventFoldEnd pairing =
  case pairingRightEmptyForcesLeftEmpty pairing of
    chronologicalEmpty =>
      case pendingChronologyEmptyForcesPendingEmpty pendingLeft
        chronologicalEmpty of
        Refl => RegistrationCorrespondenceEnd
synthesizeRightRegistrationScanner
  (RegistrationSideEventFoldNonRegistration action transition rest actionExact
    notRegistration laterFold) pairing =
      SkipRightNonRegistration action transition rest actionExact
        notRegistration
        (synthesizeRightRegistrationScanner laterFold pairing)
synthesizeRightRegistrationScanner
  (RegistrationSideEventFoldDeleted transition rest actionExact deleted
    laterFold) pairing =
      DiscardRightDeletedRegistration transition rest actionExact deleted
        (synthesizeRightRegistrationScanner laterFold pairing)
synthesizeRightRegistrationScanner {pendingLeft}
  (RegistrationSideEventFoldSurviving transition rest actionExact surviving
    laterFold) pairing =
      case extractPairingRight pairing RemoveListHere of
        MkPairingRightExtraction leftEvent chronologicalRemainder matched
          leftRemoval laterPairing =>
            case pendingRemovalDecomposition {pending = pendingLeft}
              leftRemoval of
              MkPendingRemovalDecomposition before after pendingSplit
                remainderSplit =>
                  case pendingSplit of
                    Refl =>
                      case pendingChronologyFromReversed chronologicalRemainder
                        (before ++ after) remainderSplit of
                        Refl => MatchRightWithPendingLeft transition rest
                          actionExact surviving before leftEvent after matched
                          (synthesizeRightRegistrationScanner laterFold
                            laterPairing)

0 synthesizeRegistrationScanner :
  {leftOrdinal : Nat} -> {leftIndex, leftResultIndex :
    RegistrationIndexState name} ->
  {leftFirst, leftFinal : SystemState name key value world error} ->
  {left : Transitions leftFirst leftFinal} ->
  {leftScan : RegistrationSideScan nameEq leftOrdinal leftIndex left
    leftResultIndex} ->
  {leftEvents : List (RegistrationEvent name key world error value)} ->
  {rightOrdinal : Nat} -> {rightIndex, rightResultIndex :
    RegistrationIndexState name} ->
  {rightFirst, rightFinal : SystemState name key value world error} ->
  {right : Transitions rightFirst rightFinal} ->
  {rightScan : RegistrationSideScan nameEq rightOrdinal rightIndex right
    rightResultIndex} ->
  {rightEvents : List (RegistrationEvent name key world error value)} ->
  {pendingLeft : List (RegistrationEvent name key world error value)} ->
  RegistrationSideEventFold leftScan leftEvents ->
  RegistrationSideEventFold rightScan rightEvents ->
  RegistrationPairing renaming
    (pendingChronology pendingLeft leftEvents) rightEvents ->
  RegistrationTraceCorrespondence nameEq renaming
    leftOrdinal leftIndex left leftResultIndex
    rightOrdinal rightIndex right rightResultIndex pendingLeft []
synthesizeRegistrationScanner RegistrationSideEventFoldEnd rightFold pairing =
  synthesizeRightRegistrationScanner rightFold pairing
synthesizeRegistrationScanner
  (RegistrationSideEventFoldNonRegistration action transition rest actionExact
    notRegistration laterFold) rightFold pairing =
      SkipLeftNonRegistration action transition rest actionExact notRegistration
        (synthesizeRegistrationScanner laterFold rightFold pairing)
synthesizeRegistrationScanner
  (RegistrationSideEventFoldDeleted transition rest actionExact deleted
    laterFold) rightFold pairing =
      DiscardLeftDeletedRegistration transition rest actionExact deleted
        (synthesizeRegistrationScanner laterFold rightFold pairing)
synthesizeRegistrationScanner {pendingLeft}
  (RegistrationSideEventFoldSurviving transition rest actionExact surviving
    laterFold) rightFold pairing =
      QueueLeftGeneratedRegistration transition rest actionExact surviving
        (synthesizeRegistrationScanner {pendingLeft = _ :: pendingLeft}
          laterFold rightFold pairing)

0 composeRegistrationCorrespondence :
  {initial, leftFinal, middleFinal, rightFinal :
    SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {middleTrace : Transitions initial middleFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  (leftRegistrations : RegistrationCorrespondenceByGeneration nameEq
    leftRenaming leftTrace middleTrace) ->
  (rightRegistrations : RegistrationCorrespondenceByGeneration nameEq
    rightRenaming middleTrace rightTrace) ->
  RegistrationCorrespondenceByGeneration nameEq
    (composeGenerationBijection leftRenaming rightRenaming)
    leftTrace rightTrace
composeRegistrationCorrespondence leftRegistrations rightRegistrations =
  case acceptedComposedRegistrationPairing leftRegistrations
    rightRegistrations of
    MkAcceptedComposedRegistrationPairing
      (MkAlignedFiniteRegistrationProjection leftPlan leftScan middleScan
        leftEvents middleEvents leftPlanFold leftScanFold middleScanFold)
      (MkAlignedFiniteRegistrationProjection middlePlan otherMiddleScan rightScan
        otherMiddleEvents rightEvents rightPlanFold otherMiddleScanFold
        rightScanFold)
      middleSame pairing =>
        MkRegistrationCorrespondenceByGeneration
          (leftFinalIndex leftRegistrations)
          (rightFinalIndex rightRegistrations)
          (synthesizeRegistrationScanner leftScanFold rightScanFold pairing)

data CurrentGenerationCompositionResult :
  (outerVestigial, middleVestigial : Type) ->
  (mappedThrough : RegistrationGeneration name -> Type) -> Type where
  CurrentOuterVestigial : outerVestigial ->
    CurrentGenerationCompositionResult outerVestigial middleVestigial
      mappedThrough
  CurrentMiddleVestigial : middleVestigial ->
    CurrentGenerationCompositionResult outerVestigial middleVestigial
      mappedThrough
  CurrentMappedThrough :
    (generation : RegistrationGeneration name) -> mappedThrough generation ->
    CurrentGenerationCompositionResult outerVestigial middleVestigial
      mappedThrough

0 classifyForwardCurrentGeneration :
  {initial, leftFinal, middleFinal, rightFinal :
    SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {middleTrace : Transitions initial middleFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  (leftRenaming, rightRenaming : RegistrationGenerationBijection name) ->
  (leftRegistrations : RegistrationCorrespondenceByGeneration nameEq
    leftRenaming leftTrace middleTrace) ->
  (rightRegistrations : RegistrationCorrespondenceByGeneration nameEq
    rightRenaming middleTrace rightTrace) ->
  (leftCurrent : CurrentEndpointRenaming nameEq keyEq leftRenaming leftTrace
    middleTrace leftRegistrations) ->
  (rightCurrent : CurrentEndpointRenaming nameEq keyEq rightRenaming middleTrace
    rightTrace rightRegistrations) ->
  (selected : name) -> (leftGeneration : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} selected
    (leftFinalGenerations leftRegistrations) = Just leftGeneration ->
  CurrentGenerationCompositionResult
    (VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations leftRegistrations)
      (leftDeletedGenerations leftRegistrations) selected leftFinal)
    (VestigialEndpointGeneration name key world error value nameEq keyEq
      (leftFinalGenerations rightRegistrations)
      (leftDeletedGenerations rightRegistrations)
      (renameForward (currentNameBijection leftCurrent) selected) middleFinal)
    (\rightGeneration =>
      (generationForward
          (composeGenerationBijection leftRenaming rightRenaming)
          leftGeneration = rightGeneration,
       lookupCurrentGeneration @{nameEq}
         (renameForward (currentNameBijection rightCurrent)
           (renameForward (currentNameBijection leftCurrent) selected))
         (rightFinalGenerations rightRegistrations) = Just rightGeneration))
classifyForwardCurrentGeneration leftRenaming rightRenaming leftRegistrations
  rightRegistrations leftCurrent rightCurrent selected leftGeneration found =
    case leftCurrentGenerationMapped leftCurrent selected leftGeneration found of
      Left vestigial => CurrentOuterVestigial vestigial
      Right (middleGeneration ** (leftMapped, middleFound)) =>
        let synchronization = synchronizeMiddleRegistrationScanners
              leftRegistrations rightRegistrations
            transportedMiddleFound = replace
              {p = \generations => lookupCurrentGeneration @{nameEq}
                (renameForward (currentNameBijection leftCurrent) selected)
                generations = Just middleGeneration}
              (sharedMiddleLiveGenerationsSame synchronization) middleFound
        in case leftCurrentGenerationMapped rightCurrent
          (renameForward (currentNameBijection leftCurrent) selected)
          middleGeneration transportedMiddleFound of
          Left vestigial => CurrentMiddleVestigial vestigial
          Right (rightGeneration ** (rightMapped, rightFound)) =>
            CurrentMappedThrough rightGeneration
              (trans (cong (generationForward rightRenaming) leftMapped)
                rightMapped,
               rightFound)

0 classifyReverseCurrentGeneration :
  {initial, leftFinal, middleFinal, rightFinal :
    SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {middleTrace : Transitions initial middleFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  (leftRenaming, rightRenaming : RegistrationGenerationBijection name) ->
  (leftRegistrations : RegistrationCorrespondenceByGeneration nameEq
    leftRenaming leftTrace middleTrace) ->
  (rightRegistrations : RegistrationCorrespondenceByGeneration nameEq
    rightRenaming middleTrace rightTrace) ->
  (leftCurrent : CurrentEndpointRenaming nameEq keyEq leftRenaming leftTrace
    middleTrace leftRegistrations) ->
  (rightCurrent : CurrentEndpointRenaming nameEq keyEq rightRenaming middleTrace
    rightTrace rightRegistrations) ->
  (selected : name) -> (rightGeneration : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} selected
    (rightFinalGenerations rightRegistrations) = Just rightGeneration ->
  CurrentGenerationCompositionResult
    (VestigialEndpointGeneration name key world error value nameEq keyEq
      (rightFinalGenerations rightRegistrations)
      (rightDeletedGenerations rightRegistrations) selected rightFinal)
    (VestigialEndpointGeneration name key world error value nameEq keyEq
      (rightFinalGenerations leftRegistrations)
      (rightDeletedGenerations leftRegistrations)
      (renameBackward (currentNameBijection rightCurrent) selected) middleFinal)
    (\leftGeneration =>
      (generationBackward
          (composeGenerationBijection leftRenaming rightRenaming)
          rightGeneration = leftGeneration,
       lookupCurrentGeneration @{nameEq}
         (renameBackward (currentNameBijection leftCurrent)
           (renameBackward (currentNameBijection rightCurrent) selected))
         (leftFinalGenerations leftRegistrations) = Just leftGeneration))
classifyReverseCurrentGeneration leftRenaming rightRenaming leftRegistrations
  rightRegistrations leftCurrent rightCurrent selected rightGeneration found =
    case rightCurrentGenerationMapped rightCurrent selected rightGeneration
      found of
      Left vestigial => CurrentOuterVestigial vestigial
      Right (middleGeneration ** (rightMapped, middleFound)) =>
        let synchronization = synchronizeMiddleRegistrationScanners
              leftRegistrations rightRegistrations
            transportedMiddleFound = replace
              {p = \generations => lookupCurrentGeneration @{nameEq}
                (renameBackward (currentNameBijection rightCurrent) selected)
                generations = Just middleGeneration}
              (sym (sharedMiddleLiveGenerationsSame synchronization))
              middleFound
        in case rightCurrentGenerationMapped leftCurrent
          (renameBackward (currentNameBijection rightCurrent) selected)
          middleGeneration transportedMiddleFound of
          Left vestigial => CurrentMiddleVestigial vestigial
          Right (leftGeneration ** (leftMapped, leftFound)) =>
            CurrentMappedThrough leftGeneration
              (trans (cong (generationBackward leftRenaming) rightMapped)
                leftMapped,
               leftFound)

0 retargetVestigialEndpointIndex :
  {fromIndex, toIndex : RegistrationIndexState name} ->
  fromIndex = toIndex ->
  VestigialEndpointGeneration name key world error value nameEq keyEq
    (indexedLiveGenerations fromIndex) (indexedDeletedGenerations fromIndex)
    selected state ->
  VestigialEndpointGeneration name key world error value nameEq keyEq
    (indexedLiveGenerations toIndex) (indexedDeletedGenerations toIndex)
    selected state
retargetVestigialEndpointIndex Refl vestigial = vestigial

||| The sole name bijection accepted by a replayed canonical endpoint bridge.
||| Making this index explicit prevents a bridge producer from choosing an
||| arbitrary bijection and supplying a later propositional repair.
public export
expectedBridgeBijection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace ->
  NameBijection name
expectedBridgeBijection sameInputs =
  currentNameBijection (endpointRenaming sameInputs)

||| Exact bridge from an operationally replayed left block trace to the right
||| canonical endpoint.  The left trace need not itself be a `CanonicalSchedule`:
||| round 4 exhibited accepted vestigial intermediates for which the inverse
||| right order cannot linearize the left full `SupportPath` relation.  Its sole
||| constructor stores all four semantic clauses directly at the expected
||| endpoint bijection; no caller-selected bijection or reindexing proof exists.
public export
record ReplayedCanonicalEndpointBridge
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal, replayedLeftFinal :
    SystemState name key value world error}
  (leftTrace : Transitions initial leftFinal)
  (rightTrace : Transitions initial rightFinal)
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace)
  (replayedLeftTrace : Transitions initial replayedLeftFinal)
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital)) replayedLeftTrace)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) where
  constructor MkReplayedCanonicalEndpointBridge
  0 replayBridgeAmbient : worldState replayedLeftFinal =
    worldState (canonicalFinal (canonicalSchedule rightCapital))
  0 replayBridgeTables : (n : name) -> (k : key) ->
    lookupBinding {key = key} {value = value} k
      (effectTables (projectEffectState @{nameEq} replayedLeftFinal) n) =
    lookupBinding {key = key} {value = value} k
      (effectTables (projectEffectState @{nameEq}
        (canonicalFinal (canonicalSchedule rightCapital)))
        (renameForward (expectedBridgeBijection sameInputs) n))
  0 replayBridgeControls : (n : name) ->
    MaybeFiberRelatedBy (expectedBridgeBijection sameInputs)
      (lookupFiber @{nameEq} {key = key} {value = value} {world = world}
        {error = error} n (registry replayedLeftFinal))
      (lookupFiber @{nameEq} {key = key} {value = value} {world = world}
        {error = error} (renameForward (expectedBridgeBijection sameInputs) n)
        (registry (canonicalFinal (canonicalSchedule rightCapital))))
  0 replayedGeneratedBirthMatched :
    {child, parent : name} ->
    {component : Component key value world error} ->
    (replayedOccurrence : LocatedGeneratedRegistration child parent component
      replayedLeftTrace) ->
    (isSupported {name = name} {key = key} {value = value} {world = world}
      {error = error} @{nameEq} @{keyEq} child leftFinal = True) ->
    (sourceOccurrence : LocatedGeneratedRegistration child parent component
      (canonicalTrace (canonicalSchedule leftCapital)) **
      (sourceOccurrence = replayGeneratedRegistrationOrigin replayedOccurrences
        replayedOccurrence,
       (rightOccurrence : LocatedGeneratedRegistration
         (renameForward (expectedBridgeBijection sameInputs) child)
         (renameForward (expectedBridgeBijection sameInputs) parent) component
         (canonicalTrace (canonicalSchedule rightCapital)) **
         generationForward (generatedGenerationBijection sameInputs)
           (registrationGeneration
             (replayGeneratedRegistrationOrigin
               (canonicalOccurrenceCorrespondence leftCapital)
               sourceOccurrence)) =
         registrationGeneration
           (replayGeneratedRegistrationOrigin
             (canonicalOccurrenceCorrespondence rightCapital)
             rightOccurrence))))

||| Record-style compatibility eliminator for the constructor-owned bijection.
public export
replayBridgeBijection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal, replayedLeftFinal :
    SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  {sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace} ->
  {replayedLeftTrace : Transitions initial replayedLeftFinal} ->
  {replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital))
      replayedLeftTrace} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace} ->
  ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital replayedLeftTrace
      replayedOccurrences rightCapital ->
  NameBijection name
replayBridgeBijection {sameInputs} bridge = expectedBridgeBijection sameInputs

||| The exported fixedness witness is constructor-owned and definitionally
||| reflexive, rather than an obligation accepted from a producer.
public export
0 replayBridgeBijectionFixed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal, replayedLeftFinal :
    SystemState name key value world error} ->
  {leftTrace : Transitions initial leftFinal} ->
  {rightTrace : Transitions initial rightFinal} ->
  {sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace} ->
  {replayedLeftTrace : Transitions initial replayedLeftFinal} ->
  {replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital))
      replayedLeftTrace} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace} ->
  (bridge : ReplayedCanonicalEndpointBridge name key world error value protocol
    nameEq keyEq leftTrace rightTrace sameInputs leftCapital replayedLeftTrace
      replayedOccurrences rightCapital) ->
  replayBridgeBijection bridge =
    currentNameBijection (endpointRenaming sameInputs)
replayBridgeBijectionFixed bridge = Refl

||| Typed link from each one-trace withdrawal to the accepted two-trace
||| registration scanner.  The trace correspondence is exposed at its exact
||| index, and every canonical endpoint withdrawal is a member of the scanner's
||| left/right deleted-generation list with its original closed-parent
||| classification still available.
public export
record AcceptedDeletionScannerCapital
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  (leftTrace : Transitions initial leftFinal)
  (rightTrace : Transitions initial rightFinal)
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) where
  constructor MkAcceptedDeletionScannerCapital
  acceptedRegistrationTrace : RegistrationTraceCorrespondence nameEq
    (generatedGenerationBijection sameInputs)
    0 (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex)
    leftTrace (leftFinalIndex (generatedRegistrationTree sameInputs))
    0 (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex)
    rightTrace (rightFinalIndex (generatedRegistrationTree sameInputs)) [] []
  0 leftWithdrawnInAcceptedScanner :
    (generation : RegistrationGeneration name) ->
    Elem generation (endpointWithdrawnGenerations
      (canonicalEndpoint (canonicalSchedule leftCapital))) ->
    Elem generation (leftDeletedGenerations
      (generatedRegistrationTree sameInputs))
  0 rightWithdrawnInAcceptedScanner :
    (generation : RegistrationGeneration name) ->
    Elem generation (endpointWithdrawnGenerations
      (canonicalEndpoint (canonicalSchedule rightCapital))) ->
    Elem generation (rightDeletedGenerations
      (generatedRegistrationTree sameInputs))
  leftDeletedClosingClassification :
    (generation : RegistrationGeneration name) ->
    (withdrawn : Elem generation (endpointWithdrawnGenerations
      (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
    DeletedGenerationClassification name key world error value nameEq leftTrace
      generation
  rightDeletedClosingClassification :
    (generation : RegistrationGeneration name) ->
    (withdrawn : Elem generation (endpointWithdrawnGenerations
      (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
    DeletedGenerationClassification name key world error value nameEq rightTrace
      generation

||| Exact producer boundary for O21 scanner capital.  No deleted-set membership
||| is accepted as an input: the two one-trace classifiers are fed to the
||| left/right scanner-discard inductions against the *accepted* correspondence
||| stored by `sameInputs`.
public export
0 acceptedDeletionScannerCapitalSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital
acceptedDeletionScannerCapitalSpike nameEq keyEq protocol leftTrace rightTrace
  sameInputs leftCapital rightCapital =
    MkAcceptedDeletionScannerCapital
      (generationTraceCorrespondence (generatedRegistrationTree sameInputs))
      (\generation, withdrawn =>
        deletedClassificationForcesLeftScannerDiscardSpike nameEq
          (generatedGenerationBijection sameInputs)
          (leftFinalIndex (generatedRegistrationTree sameInputs))
          (rightFinalIndex (generatedRegistrationTree sameInputs))
          (generationTraceCorrespondence (generatedRegistrationTree sameInputs))
          generation
          (canonicalWithdrawnClassified leftCapital generation withdrawn))
      (\generation, withdrawn =>
        deletedClassificationForcesRightScannerDiscardSpike nameEq
          (generatedGenerationBijection sameInputs)
          (leftFinalIndex (generatedRegistrationTree sameInputs))
          (rightFinalIndex (generatedRegistrationTree sameInputs))
          (generationTraceCorrespondence (generatedRegistrationTree sameInputs))
          generation
          (canonicalWithdrawnClassified rightCapital generation withdrawn))
      (canonicalWithdrawnClassified leftCapital)
      (canonicalWithdrawnClassified rightCapital)

||| Every accepted scanner step now retains its constructor class.  Generated
||| registration events additionally retain the exact raw name and birth
||| ordinal; discard evidence can no longer be simulated by an unrelated skip.
public export
data ScannerEvent : Type -> Type where
  ScannerLeftNonRegistration : Nat -> ScannerEvent name
  ScannerRightNonRegistration : Nat -> ScannerEvent name
  ScannerLeftDiscard : RegistrationGeneration name -> ScannerEvent name
  ScannerRightDiscard : RegistrationGeneration name -> ScannerEvent name
  ScannerLeftQueue : RegistrationGeneration name -> ScannerEvent name
  ScannerRightQueue : RegistrationGeneration name -> ScannerEvent name
  ScannerLeftMatch : RegistrationGeneration name -> ScannerEvent name
  ScannerRightMatch : RegistrationGeneration name -> ScannerEvent name

public export
0 scannerEventSequence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {renaming : RegistrationGenerationBijection name} ->
  {leftOrdinal : Nat} -> {leftIndex : RegistrationIndexState name} ->
  {leftFirst, leftFinal : SystemState name key value world error} ->
  {left : Transitions leftFirst leftFinal} ->
  {leftResultIndex : RegistrationIndexState name} ->
  {rightOrdinal : Nat} -> {rightIndex : RegistrationIndexState name} ->
  {rightFirst, rightFinal : SystemState name key value world error} ->
  {right : Transitions rightFirst rightFinal} ->
  {rightResultIndex : RegistrationIndexState name} ->
  {pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)} ->
  RegistrationTraceCorrespondence nameEq renaming leftOrdinal leftIndex left
    leftResultIndex rightOrdinal rightIndex right rightResultIndex pendingLeft
    pendingRight -> List (ScannerEvent name)
scannerEventSequence RegistrationCorrespondenceEnd = []
scannerEventSequence {leftOrdinal}
  (SkipLeftNonRegistration _ _ _ _ _ rest) =
    ScannerLeftNonRegistration leftOrdinal :: scannerEventSequence rest
scannerEventSequence {rightOrdinal}
  (SkipRightNonRegistration _ _ _ _ _ rest) =
    ScannerRightNonRegistration rightOrdinal :: scannerEventSequence rest
scannerEventSequence {leftOrdinal}
  (DiscardLeftDeletedRegistration {child} _ _ _ _ rest) =
    ScannerLeftDiscard (MkRegistrationGeneration child leftOrdinal) ::
      scannerEventSequence rest
scannerEventSequence {rightOrdinal}
  (DiscardRightDeletedRegistration {child} _ _ _ _ rest) =
    ScannerRightDiscard (MkRegistrationGeneration child rightOrdinal) ::
      scannerEventSequence rest
scannerEventSequence {leftOrdinal}
  (QueueLeftGeneratedRegistration {child} _ _ _ _ rest) =
    ScannerLeftQueue (MkRegistrationGeneration child leftOrdinal) ::
      scannerEventSequence rest
scannerEventSequence {rightOrdinal}
  (QueueRightGeneratedRegistration {child} _ _ _ _ rest) =
    ScannerRightQueue (MkRegistrationGeneration child rightOrdinal) ::
      scannerEventSequence rest
scannerEventSequence {leftOrdinal}
  (MatchLeftWithPendingRight {child} _ _ _ _ _ _ _ _ rest) =
    ScannerLeftMatch (MkRegistrationGeneration child leftOrdinal) ::
      scannerEventSequence rest
scannerEventSequence {rightOrdinal}
  (MatchRightWithPendingLeft {child} _ _ _ _ _ _ _ _ rest) =
    ScannerRightMatch (MkRegistrationGeneration child rightOrdinal) ::
      scannerEventSequence rest

||| The four exact target discards—not merely four side labels—alternate in the
||| accepted scanner.  Pairwise `BeforeIn` witnesses tie each ordinal to its
||| real discard constructor and reject clumped target deletions.
public export
0 TargetDiscardsInterleaved :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {renaming : RegistrationGenerationBijection name} ->
  {leftOrdinal : Nat} -> {leftIndex : RegistrationIndexState name} ->
  {leftFirst, leftFinal : SystemState name key value world error} ->
  {left : Transitions leftFirst leftFinal} ->
  {leftResultIndex : RegistrationIndexState name} ->
  {rightOrdinal : Nat} -> {rightIndex : RegistrationIndexState name} ->
  {rightFirst, rightFinal : SystemState name key value world error} ->
  {right : Transitions rightFirst rightFinal} ->
  {rightResultIndex : RegistrationIndexState name} ->
  {pendingLeft, pendingRight :
    List (RegistrationEvent name key world error value)} ->
  (correspondence : RegistrationTraceCorrespondence nameEq renaming leftOrdinal
    leftIndex left leftResultIndex rightOrdinal rightIndex right rightResultIndex
    pendingLeft pendingRight) ->
  (leftEarlier, leftLater, rightEarlier, rightLater :
    RegistrationGeneration name) -> Type
TargetDiscardsInterleaved correspondence leftEarlier leftLater rightEarlier
  rightLater =
    ( BeforeIn (ScannerLeftDiscard leftEarlier)
        (ScannerRightDiscard rightEarlier) (scannerEventSequence correspondence)
    , BeforeIn (ScannerRightDiscard rightEarlier)
        (ScannerLeftDiscard leftLater) (scannerEventSequence correspondence)
    , BeforeIn (ScannerLeftDiscard leftLater)
        (ScannerRightDiscard rightLater) (scannerEventSequence correspondence)
    )

||| Same-raw-name/multiple-birth regression at accepted indices.  Each exact
||| generation has both scanner-position evidence and final-list membership.
public export
record SameRawNameScannerRegression
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  (leftTrace : Transitions initial leftFinal)
  (rightTrace : Transitions initial rightFinal)
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace rightTrace)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace)
  (leftEarlier, leftLater, rightEarlier, rightLater :
    RegistrationGeneration name) where
  constructor MkSameRawNameScannerRegression
  targetedDiscardsInterleaved : TargetDiscardsInterleaved
    (generationTraceCorrespondence (generatedRegistrationTree sameInputs))
    leftEarlier leftLater rightEarlier rightLater
  0 leftRawNameReused : generationName leftEarlier = generationName leftLater
  0 rightRawNameReused : generationName rightEarlier = generationName rightLater
  0 leftBirthsDistinct : Not (leftEarlier = leftLater)
  0 rightBirthsDistinct : Not (rightEarlier = rightLater)
  0 leftEarlierDeletedExactly : Elem leftEarlier
    (leftDeletedGenerations (generatedRegistrationTree sameInputs))
  0 leftLaterDeletedExactly : Elem leftLater
    (leftDeletedGenerations (generatedRegistrationTree sameInputs))
  0 rightEarlierDeletedExactly : Elem rightEarlier
    (rightDeletedGenerations (generatedRegistrationTree sameInputs))
  0 rightLaterDeletedExactly : Elem rightLater
    (rightDeletedGenerations (generatedRegistrationTree sameInputs))

public export
sameRawNameScannerRegression :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (leftEarlier, leftLater, rightEarlier, rightLater :
    RegistrationGeneration name) ->
  generationName leftEarlier = generationName leftLater ->
  generationName rightEarlier = generationName rightLater ->
  Not (generationBirthOrdinal leftEarlier = generationBirthOrdinal leftLater) ->
  Not (generationBirthOrdinal rightEarlier = generationBirthOrdinal rightLater) ->
  Elem leftEarlier (endpointWithdrawnGenerations
    (canonicalEndpoint (canonicalSchedule leftCapital))) ->
  Elem leftLater (endpointWithdrawnGenerations
    (canonicalEndpoint (canonicalSchedule leftCapital))) ->
  Elem rightEarlier (endpointWithdrawnGenerations
    (canonicalEndpoint (canonicalSchedule rightCapital))) ->
  Elem rightLater (endpointWithdrawnGenerations
    (canonicalEndpoint (canonicalSchedule rightCapital))) ->
  TargetDiscardsInterleaved
    (generationTraceCorrespondence (generatedRegistrationTree sameInputs))
    leftEarlier leftLater rightEarlier rightLater ->
  SameRawNameScannerRegression name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital leftEarlier leftLater
    rightEarlier rightLater
sameRawNameScannerRegression nameEq keyEq protocol leftTrace rightTrace sameInputs
  leftCapital rightCapital leftEarlier leftLater rightEarlier rightLater
  leftNames rightNames leftOrdinals rightOrdinals leftEarlierWithdrawn
  leftLaterWithdrawn rightEarlierWithdrawn rightLaterWithdrawn interleaved =
    MkSameRawNameScannerRegression interleaved leftNames rightNames
      (\same => leftOrdinals (cong generationBirthOrdinal same))
      (\same => rightOrdinals (cong generationBirthOrdinal same))
      (leftWithdrawnInAcceptedScanner
        (acceptedDeletionScannerCapitalSpike nameEq keyEq protocol leftTrace
          rightTrace sameInputs leftCapital rightCapital)
        leftEarlier leftEarlierWithdrawn)
      (leftWithdrawnInAcceptedScanner
        (acceptedDeletionScannerCapitalSpike nameEq keyEq protocol leftTrace
          rightTrace sameInputs leftCapital rightCapital)
        leftLater leftLaterWithdrawn)
      (rightWithdrawnInAcceptedScanner
        (acceptedDeletionScannerCapitalSpike nameEq keyEq protocol leftTrace
          rightTrace sameInputs leftCapital rightCapital)
        rightEarlier rightEarlierWithdrawn)
      (rightWithdrawnInAcceptedScanner
        (acceptedDeletionScannerCapitalSpike nameEq keyEq protocol leftTrace
          rightTrace sameInputs leftCapital rightCapital)
        rightLater rightLaterWithdrawn)

||| Concrete executable scanner-index regression.  It is intentionally retained
||| in the branch (rather than only in /tmp): the same raw name is born at exact
||| left ordinals 6/18 and right ordinals 9/14, and three different cross-side
||| schedules compute the same exact per-side deleted lists.
FixtureValue : Unit -> Type
FixtureValue _ = Unit

fixtureSpec : CoeffectSpec Unit
fixtureSpec = MkCoeffectSpec [] UniqueNil

fixtureComponent : Component Unit FixtureValue Unit String
fixtureComponent = MkComponent fixtureSpec fixtureSpec []

public export
record ConcreteScannerIndexes where
  constructor MkConcreteScannerIndexes
  concreteLeftIndex : RegistrationIndexState Nat
  concreteRightIndex : RegistrationIndexState Nat

concreteEmptyIndexes : ConcreteScannerIndexes
concreteEmptyIndexes = MkConcreteScannerIndexes
  DGamma.CP3.emptyRegistrationIndex DGamma.CP3.emptyRegistrationIndex

advanceConcreteScannerEvent : ScannerEvent Nat -> ConcreteScannerIndexes ->
  ConcreteScannerIndexes
advanceConcreteScannerEvent
  (ScannerLeftDiscard (MkRegistrationGeneration child ordinal))
  (MkConcreteScannerIndexes left right) =
    MkConcreteScannerIndexes
      (advanceDeletedRegistrationIndex ordinal child 0 fixtureComponent left)
      right
advanceConcreteScannerEvent
  (ScannerRightDiscard (MkRegistrationGeneration child ordinal))
  (MkConcreteScannerIndexes left right) =
    MkConcreteScannerIndexes left
      (advanceDeletedRegistrationIndex ordinal child 0 fixtureComponent right)
advanceConcreteScannerEvent _ indexes = indexes

runConcreteScannerEvents : List (ScannerEvent Nat) -> ConcreteScannerIndexes ->
  ConcreteScannerIndexes
runConcreteScannerEvents [] indexes = indexes
runConcreteScannerEvents (event :: rest) indexes =
  runConcreteScannerEvents rest (advanceConcreteScannerEvent event indexes)

public export
leftBirth6 : RegistrationGeneration Nat
leftBirth6 = MkRegistrationGeneration 1 6

public export
leftBirth18 : RegistrationGeneration Nat
leftBirth18 = MkRegistrationGeneration 1 18

public export
rightBirth9 : RegistrationGeneration Nat
rightBirth9 = MkRegistrationGeneration 1 9

public export
rightBirth14 : RegistrationGeneration Nat
rightBirth14 = MkRegistrationGeneration 1 14

concreteTargetDiscardOrder : List (ScannerEvent Nat)
concreteTargetDiscardOrder =
  [ ScannerLeftDiscard leftBirth6
  , ScannerRightDiscard rightBirth9
  , ScannerLeftDiscard leftBirth18
  , ScannerRightDiscard rightBirth14
  ]

concreteReorderedTargetDiscards : List (ScannerEvent Nat)
concreteReorderedTargetDiscards =
  [ ScannerRightDiscard rightBirth9
  , ScannerLeftDiscard leftBirth6
  , ScannerRightDiscard rightBirth14
  , ScannerLeftDiscard leftBirth18
  ]

concreteThirdTargetDiscards : List (ScannerEvent Nat)
concreteThirdTargetDiscards =
  [ ScannerLeftDiscard leftBirth6
  , ScannerRightDiscard rightBirth9
  , ScannerRightDiscard rightBirth14
  , ScannerLeftDiscard leftBirth18
  ]

public export
concreteTargetFinalIndexes : ConcreteScannerIndexes
concreteTargetFinalIndexes =
  runConcreteScannerEvents concreteTargetDiscardOrder concreteEmptyIndexes

public export
concreteReorderedFinalIndexes : ConcreteScannerIndexes
concreteReorderedFinalIndexes =
  runConcreteScannerEvents concreteReorderedTargetDiscards concreteEmptyIndexes

public export
concreteThirdFinalIndexes : ConcreteScannerIndexes
concreteThirdFinalIndexes =
  runConcreteScannerEvents concreteThirdTargetDiscards concreteEmptyIndexes

public export
0 concreteTargetIndexesExact :
  DGamma.CP5ConfluenceRenamingCompositionSpike.concreteTargetFinalIndexes =
    MkConcreteScannerIndexes
      (MkRegistrationIndexState
        [(1, DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth18)] [] []
        [ DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth18
        , DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth6 ])
      (MkRegistrationIndexState
        [(1, DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth14)] [] []
        [ DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth14
        , DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth9 ])
concreteTargetIndexesExact = Refl

public export
0 concreteReorderedIndexesExact :
  DGamma.CP5ConfluenceRenamingCompositionSpike.concreteReorderedFinalIndexes =
    MkConcreteScannerIndexes
      (MkRegistrationIndexState
        [(1, DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth18)] [] []
        [ DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth18
        , DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth6 ])
      (MkRegistrationIndexState
        [(1, DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth14)] [] []
        [ DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth14
        , DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth9 ])
concreteReorderedIndexesExact = Refl

public export
0 concreteThirdIndexesExact :
  DGamma.CP5ConfluenceRenamingCompositionSpike.concreteThirdFinalIndexes =
    MkConcreteScannerIndexes
      (MkRegistrationIndexState
        [(1, DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth18)] [] []
        [ DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth18
        , DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth6 ])
      (MkRegistrationIndexState
        [(1, DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth14)] [] []
        [ DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth14
        , DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth9 ])
concreteThirdIndexesExact = Refl

public export
0 concreteTargetDeletedListsExact :
  ( indexedDeletedGenerations (concreteLeftIndex
      DGamma.CP5ConfluenceRenamingCompositionSpike.concreteTargetFinalIndexes) =
      [ DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth18
      , DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth6 ]
  , indexedDeletedGenerations (concreteRightIndex
      DGamma.CP5ConfluenceRenamingCompositionSpike.concreteTargetFinalIndexes) =
      [ DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth14
      , DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth9 ]
  )
concreteTargetDeletedListsExact = (Refl, Refl)

public export
0 concreteReorderedDeletedListsExact :
  ( indexedDeletedGenerations (concreteLeftIndex
      DGamma.CP5ConfluenceRenamingCompositionSpike.concreteReorderedFinalIndexes) =
      [ DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth18
      , DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth6 ]
  , indexedDeletedGenerations (concreteRightIndex
      DGamma.CP5ConfluenceRenamingCompositionSpike.concreteReorderedFinalIndexes) =
      [ DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth14
      , DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth9 ]
  )
concreteReorderedDeletedListsExact = (Refl, Refl)

public export
0 concreteThirdDeletedListsExact :
  ( indexedDeletedGenerations (concreteLeftIndex
      DGamma.CP5ConfluenceRenamingCompositionSpike.concreteThirdFinalIndexes) =
      [ DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth18
      , DGamma.CP5ConfluenceRenamingCompositionSpike.leftBirth6 ]
  , indexedDeletedGenerations (concreteRightIndex
      DGamma.CP5ConfluenceRenamingCompositionSpike.concreteThirdFinalIndexes) =
      [ DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth14
      , DGamma.CP5ConfluenceRenamingCompositionSpike.rightBirth9 ]
  )
concreteThirdDeletedListsExact = (Refl, Refl)

||| Lookup equality induced by the exact ordered table equality stored in an
||| effect-state relation.  The uniqueness certificates are erased, so the
||| proof reduces after exposing both dependent contexts.
0 compositionLookupBindingFromEqualBindings :
  {key : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (wanted : key) ->
  (left, right : CoeffectContext key value) ->
  (0 same : bindings left = bindings right) ->
  lookupBinding @{keyEq} wanted left = lookupBinding @{keyEq} wanted right
compositionLookupBindingFromEqualBindings keyEq wanted
  (MkCoeffectContext leftEntries leftUnique)
  (MkCoeffectContext rightEntries rightUnique) same =
    cong (lookupEntries @{keyEq} wanted) same

||| A same-name control step may be composed on either side of a renamed step.
||| These helpers retain every runtime lifecycle field; only parent/view names
||| cross the supplied bijection.
0 parentControlThenRenamedSpike :
  {name : Type} -> {first, middle, finalParent : Parent name} ->
  (renaming : NameBijection name) -> first = middle ->
  ParentRelatedBy renaming middle finalParent ->
  ParentRelatedBy renaming first finalParent
parentControlThenRenamedSpike renaming Refl related = related

0 parentRenamedThenControlSpike :
  {name : Type} -> {first, middle, finalParent : Parent name} ->
  (renaming : NameBijection name) ->
  ParentRelatedBy renaming first middle -> middle = finalParent ->
  ParentRelatedBy renaming first finalParent
parentRenamedThenControlSpike renaming related Refl = related

0 lifecycleControlThenRenamedSpike :
  {key : Type} -> {value : key -> Type} -> {world, error, name : Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  {first, middle, finalLifecycle :
    Lifecycle key value world error name deps provision} ->
  (renaming : NameBijection name) ->
  LifecycleControlRelated first middle ->
  LifecycleRelatedBy renaming middle finalLifecycle ->
  LifecycleRelatedBy renaming first finalLifecycle
lifecycleControlThenRenamedSpike renaming (InactiveControls firstOutcome)
  (RenamedInactive secondOutcome) =
    RenamedInactive (trans firstOutcome secondOutcome)
lifecycleControlThenRenamedSpike renaming
  (ReloadingControls firstRemaining firstAccumulator firstView)
  (RenamedReloading secondRemaining secondAccumulator secondView) =
    RenamedReloading (trans firstRemaining secondRemaining)
      (\input => localStateRuntimeTransitive
        (firstAccumulator input) (secondAccumulator input))
      (trans (cong (map (renameForward renaming) . viewProviders) firstView)
        secondView)
lifecycleControlThenRenamedSpike {error} renaming
  (ActiveControls firstAccumulator firstView)
  (RenamedActive secondAccumulator secondView) =
    RenamedActive {error = error}
      (\input => localStateRuntimeTransitive
        (firstAccumulator input) (secondAccumulator input))
      (trans (cong (map (renameForward renaming) . viewProviders) firstView)
        secondView)
lifecycleControlThenRenamedSpike renaming
  (UnloadingControls firstAccumulator firstView firstOutcome)
  (RenamedUnloading secondAccumulator secondView secondOutcome) =
    RenamedUnloading
      (\input => localStateRuntimeTransitive
        (firstAccumulator input) (secondAccumulator input))
      (trans (cong (map (renameForward renaming) . viewProviders) firstView)
        secondView)
      (trans firstOutcome secondOutcome)

0 lifecycleRenamedThenControlSpike :
  {key : Type} -> {value : key -> Type} -> {world, error, name : Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  {first, middle, finalLifecycle :
    Lifecycle key value world error name deps provision} ->
  (renaming : NameBijection name) ->
  LifecycleRelatedBy renaming first middle ->
  LifecycleControlRelated middle finalLifecycle ->
  LifecycleRelatedBy renaming first finalLifecycle
lifecycleRenamedThenControlSpike renaming (RenamedInactive firstOutcome)
  (InactiveControls secondOutcome) =
    RenamedInactive (trans firstOutcome secondOutcome)
lifecycleRenamedThenControlSpike renaming
  (RenamedReloading firstRemaining firstAccumulator firstView)
  (ReloadingControls secondRemaining secondAccumulator secondView) =
    RenamedReloading (trans firstRemaining secondRemaining)
      (\input => localStateRuntimeTransitive
        (firstAccumulator input) (secondAccumulator input))
      (trans firstView (cong viewProviders secondView))
lifecycleRenamedThenControlSpike {error} renaming
  (RenamedActive firstAccumulator firstView)
  (ActiveControls secondAccumulator secondView) =
    RenamedActive {error = error}
      (\input => localStateRuntimeTransitive
        (firstAccumulator input) (secondAccumulator input))
      (trans firstView (cong viewProviders secondView))
lifecycleRenamedThenControlSpike renaming
  (RenamedUnloading firstAccumulator firstView firstOutcome)
  (UnloadingControls secondAccumulator secondView secondOutcome) =
    RenamedUnloading
      (\input => localStateRuntimeTransitive
        (firstAccumulator input) (secondAccumulator input))
      (trans firstView (cong viewProviders secondView))
      (trans firstOutcome secondOutcome)

0 fiberControlThenRenamedSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalFiber : Fiber name key value world error} ->
  (renaming : NameBijection name) ->
  FiberControlRelated first middle -> FiberRelatedBy renaming middle finalFiber ->
  FiberRelatedBy renaming first finalFiber
fiberControlThenRenamedSpike renaming
  (FibersControlRelated firstParent middleParent firstRetired middleRetired
    firstTable middleTable firstLifecycle middleLifecycle parentControl
    retiredControl lifecycleControl)
  (RenamedFibers middleParent finalParent middleRetired finalRetired middleTable
    finalTable middleLifecycle finalLifecycle parentRenamed retiredRenamed
    lifecycleRenamed) =
      RenamedFibers firstParent finalParent firstRetired finalRetired firstTable
        finalTable firstLifecycle finalLifecycle
        (parentControlThenRenamedSpike renaming parentControl parentRenamed)
        (trans retiredControl retiredRenamed)
        (lifecycleControlThenRenamedSpike renaming lifecycleControl
          lifecycleRenamed)

0 fiberRenamedThenControlSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalFiber : Fiber name key value world error} ->
  (renaming : NameBijection name) ->
  FiberRelatedBy renaming first middle -> FiberControlRelated middle finalFiber ->
  FiberRelatedBy renaming first finalFiber
fiberRenamedThenControlSpike renaming
  (RenamedFibers firstParent middleParent firstRetired middleRetired firstTable
    middleTable firstLifecycle middleLifecycle parentRenamed retiredRenamed
    lifecycleRenamed)
  (FibersControlRelated middleParent finalParent middleRetired finalRetired
    middleTable finalTable middleLifecycle finalLifecycle parentControl
    retiredControl lifecycleControl) =
      RenamedFibers firstParent finalParent firstRetired finalRetired firstTable
        finalTable firstLifecycle finalLifecycle
        (parentRenamedThenControlSpike renaming parentRenamed parentControl)
        (trans retiredRenamed retiredControl)
        (lifecycleRenamedThenControlSpike renaming lifecycleRenamed
          lifecycleControl)

0 fiberControlMaybeThenRenamedSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalFiber : Maybe (Fiber name key value world error)} ->
  (renaming : NameBijection name) ->
  FiberControlMaybeRelated first middle ->
  MaybeFiberRelatedBy renaming middle finalFiber ->
  MaybeFiberRelatedBy renaming first finalFiber
fiberControlMaybeThenRenamedSpike renaming NoControlFibers RenamedAbsent =
  RenamedAbsent
fiberControlMaybeThenRenamedSpike renaming (SomeControlFibers control)
  (RenamedPresent renamed) =
    RenamedPresent (fiberControlThenRenamedSpike renaming control renamed)

export
0 fiberRenamedMaybeThenControlSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalFiber : Maybe (Fiber name key value world error)} ->
  (renaming : NameBijection name) ->
  MaybeFiberRelatedBy renaming first middle ->
  FiberControlMaybeRelated middle finalFiber ->
  MaybeFiberRelatedBy renaming first finalFiber
fiberRenamedMaybeThenControlSpike renaming RenamedAbsent NoControlFibers =
  RenamedAbsent
fiberRenamedMaybeThenControlSpike renaming (RenamedPresent renamed)
  (SomeControlFibers control) =
    RenamedPresent (fiberRenamedThenControlSpike renaming renamed control)

||| Domain projections used by the withdrawn-name branches.  Control relations
||| never relate an absent fiber to a present one.
0 controlMaybeLeftAbsentSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {right : Maybe (Fiber name key value world error)} ->
  FiberControlMaybeRelated
    (the (Maybe (Fiber name key value world error)) Nothing) right ->
  right = Nothing
controlMaybeLeftAbsentSpike NoControlFibers = Refl

0 controlMaybeRightAbsentSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {left : Maybe (Fiber name key value world error)} ->
  FiberControlMaybeRelated left
    (the (Maybe (Fiber name key value world error)) Nothing) ->
  left = Nothing
controlMaybeRightAbsentSpike NoControlFibers = Refl

0 renamedMaybeLeftAbsentSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {right : Maybe (Fiber name key value world error)} ->
  (renaming : NameBijection name) ->
  MaybeFiberRelatedBy renaming
    (the (Maybe (Fiber name key value world error)) Nothing) right ->
  right = Nothing
renamedMaybeLeftAbsentSpike renaming RenamedAbsent = Refl

0 renamedMaybeRightAbsentSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {left : Maybe (Fiber name key value world error)} ->
  (renaming : NameBijection name) ->
  MaybeFiberRelatedBy renaming left
    (the (Maybe (Fiber name key value world error)) Nothing) ->
  left = Nothing
renamedMaybeRightAbsentSpike renaming RenamedAbsent = Refl

0 renamedAbsentFromEqualitiesSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {left, right : Maybe (Fiber name key value world error)} ->
  (renaming : NameBijection name) -> left = Nothing -> right = Nothing ->
  MaybeFiberRelatedBy renaming left right
renamedAbsentFromEqualitiesSpike renaming Refl Refl = RenamedAbsent

||| A canonical-side absence traverses the exact domain-preserving replay and
||| bridge controls.  These equations discharge the already-absent half of each
||| unilateral withdrawal branch without inspecting registry order.
0 outerRightAbsentFromLeftCanonicalAbsentSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftCanonical, replayed, rightCanonical, rightOriginal :
    Maybe (Fiber name key value world error)} ->
  (renaming : NameBijection name) -> leftCanonical = Nothing ->
  FiberControlMaybeRelated leftCanonical replayed ->
  MaybeFiberRelatedBy renaming replayed rightCanonical ->
  FiberControlMaybeRelated rightOriginal rightCanonical ->
  rightOriginal = Nothing
outerRightAbsentFromLeftCanonicalAbsentSpike renaming Refl NoControlFibers
  RenamedAbsent NoControlFibers = Refl

0 outerLeftAbsentFromRightCanonicalAbsentSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftOriginal, leftCanonical, replayed, rightCanonical :
    Maybe (Fiber name key value world error)} ->
  (renaming : NameBijection name) -> rightCanonical = Nothing ->
  MaybeFiberRelatedBy renaming replayed rightCanonical ->
  FiberControlMaybeRelated leftCanonical replayed ->
  FiberControlMaybeRelated leftOriginal leftCanonical ->
  leftOriginal = Nothing
outerLeftAbsentFromRightCanonicalAbsentSpike renaming rightAbsent bridge
  replay leftEndpoint =
    controlMaybeRightAbsentSpike
      (replace
        {p = \candidate => FiberControlMaybeRelated leftOriginal candidate}
        (controlMaybeRightAbsentSpike
          (replace
            {p = \candidate => FiberControlMaybeRelated leftCanonical candidate}
            (renamedMaybeRightAbsentSpike renaming
              (replace
                {p = \candidate => MaybeFiberRelatedBy renaming replayed
                  candidate}
                rightAbsent bridge))
            replay))
        leftEndpoint)

||| Outside both canonical withdrawal name sets, the four pointwise control
||| steps compose to an ordinary renamed fiber relation.
0 replayedCanonicalOuterControlOutsideSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftFinal, leftCanonicalFinal, replayedLeftFinal, rightCanonicalFinal,
    rightFinal : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (currentRenaming : NameBijection name) ->
  (leftWithdrawn, rightWithdrawn : List name) ->
  (leftEndpointControls : ControlEquivalentOutside
    {name = name} {key = key} {world = world} {error = error} {value = value}
    nameEq leftWithdrawn leftFinal leftCanonicalFinal) ->
  (replayedControls : ControlEquivalent name key world error value nameEq
    leftCanonicalFinal replayedLeftFinal) ->
  ((selected : name) -> MaybeFiberRelatedBy currentRenaming
    (lookupFiber @{nameEq} {key = key} {value = value} {world = world}
      {error = error} selected (registry replayedLeftFinal))
    (lookupFiber @{nameEq} {key = key} {value = value} {world = world}
      {error = error} (renameForward currentRenaming selected)
      (registry rightCanonicalFinal))) ->
  (rightEndpointControls : ControlEquivalentOutside
    {name = name} {key = key} {world = world} {error = error} {value = value}
    nameEq rightWithdrawn rightFinal rightCanonicalFinal) ->
  (selected : name) -> Not (Elem selected leftWithdrawn) ->
  Not (Elem (renameForward currentRenaming selected) rightWithdrawn) ->
  MaybeFiberRelatedBy currentRenaming
    (lookupFiber @{nameEq} {key = key} {value = value} {world = world}
      {error = error} selected (registry leftFinal))
    (lookupFiber @{nameEq} {key = key} {value = value} {world = world}
      {error = error} (renameForward currentRenaming selected)
      (registry rightFinal))
replayedCanonicalOuterControlOutsideSpike nameEq currentRenaming leftWithdrawn
  rightWithdrawn leftEndpointControls replayedControls bridgeControls
  rightEndpointControls selected leftOutside rightOutside =
    fiberRenamedMaybeThenControlSpike currentRenaming
      (fiberControlMaybeThenRenamedSpike currentRenaming
        (fiberControlMaybeTransitive
          (leftEndpointControls selected leftOutside)
          (controlPointwise replayedControls selected))
        (bridgeControls selected))
      (fiberControlMaybeSymmetric
        (rightEndpointControls
          (renameForward currentRenaming selected) rightOutside))

||| The four heterogeneous effect steps at the O21 boundary compose without
||| observing registry order.  Canonical endpoints and replay use exact table
||| equality, while the bridge already supplies pointwise renamed lookups.
0 replayedCanonicalOuterAmbientSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftFinal, leftCanonicalFinal, replayedLeftFinal, rightCanonicalFinal,
    rightFinal : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} leftFinal)
    (projectEffectState @{nameEq} leftCanonicalFinal) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} leftCanonicalFinal)
    (projectEffectState @{nameEq} replayedLeftFinal) ->
  worldState replayedLeftFinal = worldState rightCanonicalFinal ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} rightFinal)
    (projectEffectState @{nameEq} rightCanonicalFinal) ->
  worldState leftFinal = worldState rightFinal
replayedCanonicalOuterAmbientSpike nameEq keyEq leftEndpoint replayed bridge
  rightEndpoint =
    trans (ambientExact leftEndpoint)
      (trans (ambientExact replayed)
        (trans bridge (sym (ambientExact rightEndpoint))))

0 replayedCanonicalOuterTableSpike :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {leftFinal, leftCanonicalFinal, replayedLeftFinal, rightCanonicalFinal,
    rightFinal : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} leftFinal)
    (projectEffectState @{nameEq} leftCanonicalFinal) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} leftCanonicalFinal)
    (projectEffectState @{nameEq} replayedLeftFinal) ->
  (currentRenaming : NameBijection name) ->
  ((selected : name) -> (wanted : key) ->
    lookupBinding {key = key} {value = value} wanted
      (effectTables (projectEffectState @{nameEq} replayedLeftFinal) selected) =
    lookupBinding {key = key} {value = value} wanted
      (effectTables (projectEffectState @{nameEq} rightCanonicalFinal)
        (renameForward currentRenaming selected))) ->
  EffectStateRelated keyEq (projectEffectState @{nameEq} rightFinal)
    (projectEffectState @{nameEq} rightCanonicalFinal) ->
  (selected : name) -> (wanted : key) ->
  lookupBinding {key = key} {value = value} wanted
    (effectTables (projectEffectState @{nameEq} leftFinal) selected) =
  lookupBinding {key = key} {value = value} wanted
    (effectTables (projectEffectState @{nameEq} rightFinal)
      (renameForward currentRenaming selected))
replayedCanonicalOuterTableSpike nameEq keyEq leftEndpoint replayed
  currentRenaming bridge rightEndpoint selected wanted =
    trans
      (compositionLookupBindingFromEqualBindings keyEq wanted
        (effectTables (projectEffectState @{nameEq} leftFinal) selected)
        (effectTables (projectEffectState @{nameEq} leftCanonicalFinal) selected)
        (tablesExact leftEndpoint selected))
      (trans
        (compositionLookupBindingFromEqualBindings keyEq wanted
          (effectTables (projectEffectState @{nameEq} leftCanonicalFinal) selected)
          (effectTables (projectEffectState @{nameEq} replayedLeftFinal) selected)
          (tablesExact replayed selected))
        (trans (bridge selected wanted)
          (sym (compositionLookupBindingFromEqualBindings keyEq wanted
            (effectTables (projectEffectState @{nameEq} rightFinal)
              (renameForward currentRenaming selected))
            (effectTables (projectEffectState @{nameEq} rightCanonicalFinal)
              (renameForward currentRenaming selected))
            (tablesExact rightEndpoint
              (renameForward currentRenaming selected))))))

||| Exact live-environment projection of the observed L-Begin scanner update.
0 registrationBeginLiveObserved :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (ordinal : Nat) -> (actor : name) -> (live : GenerationEnvironment name) ->
  (activations : List (name, RegistrationActivation name)) ->
  (counts : List (RegistrationActivation name, Nat)) -> (deleted : List (RegistrationGeneration name)) ->
  (observed : Maybe (RegistrationGeneration name)) ->
  (lookupCurrentGeneration @{nameEq} actor live = observed) ->
  (indexedLiveGenerations (advanceRegistrationIndex @{nameEq} ordinal
    (the (Action name key value world error) (LBegin actor))
    (MkRegistrationIndexState live activations counts deleted)) = live)
registrationBeginLiveObserved name key world error value nameEq ordinal actor live activations counts deleted Nothing exact =
  rewrite exact in Refl
registrationBeginLiveObserved name key world error value nameEq ordinal actor live activations counts deleted (Just generation) exact =
  rewrite exact in Refl

0 registrationIndexLiveAdvance :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (ordinal : Nat) -> (action : Action name key value world error) -> (index : RegistrationIndexState name) ->
  (indexedLiveGenerations (advanceRegistrationIndex @{nameEq} ordinal action index) =
    advanceGenerationEnvironment @{nameEq} ordinal action (indexedLiveGenerations index))
registrationIndexLiveAdvance name key world error value nameEq ordinal (OInsert child Root component)
  (MkRegistrationIndexState live activations counts deleted) = Refl
registrationIndexLiveAdvance name key world error value nameEq ordinal (OInsert child (ChildOf parent) component)
  (MkRegistrationIndexState live activations counts deleted) = Refl
registrationIndexLiveAdvance name key world error value nameEq ordinal (ORetire actor)
  (MkRegistrationIndexState live activations counts deleted) = Refl
registrationIndexLiveAdvance name key world error value nameEq ordinal (ORemove actor)
  (MkRegistrationIndexState live activations counts deleted) = Refl
registrationIndexLiveAdvance name key world error value nameEq ordinal (LBegin actor)
  (MkRegistrationIndexState live activations counts deleted) =
    registrationBeginLiveObserved name key world error value nameEq ordinal actor live activations counts deleted
      (lookupCurrentGeneration @{nameEq} actor live) Refl
registrationIndexLiveAdvance name key world error value nameEq ordinal (LAdvance actor)
  (MkRegistrationIndexState live activations counts deleted) = Refl
registrationIndexLiveAdvance name key world error value nameEq ordinal (LDivert actor)
  (MkRegistrationIndexState live activations counts deleted) = Refl
registrationIndexLiveAdvance name key world error value nameEq ordinal (LLeave actor)
  (MkRegistrationIndexState live activations counts deleted) = Refl
registrationIndexLiveAdvance name key world error value nameEq ordinal (LUnload actor)
  (MkRegistrationIndexState live activations counts deleted) = Refl

0 registrationSurvivingLiveObserved :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (ordinal : Nat) -> (child, parent : name) -> (component : Component key value world error) ->
  (live : GenerationEnvironment name) ->
  (activations : List (name, RegistrationActivation name)) ->
  (counts : List (RegistrationActivation name, Nat)) -> (deleted : List (RegistrationGeneration name)) ->
  (observed : Maybe (RegistrationActivation name)) ->
  (lookupParentActivation @{nameEq} parent activations = observed) ->
  (indexedLiveGenerations (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent component
    (MkRegistrationIndexState live activations counts deleted)) =
    advanceGenerationEnvironment @{nameEq} ordinal (OInsert child (ChildOf parent) component) live)
registrationSurvivingLiveObserved name key world error value nameEq ordinal child parent component live activations counts deleted Nothing exact =
  rewrite exact in Refl
registrationSurvivingLiveObserved name key world error value nameEq ordinal child parent component live activations counts deleted (Just activation) exact =
  rewrite exact in Refl

||| Project the accepted scanner's OWN live environment to its exact generation
||| scan. Surviving/deleted decisions and asynchronous interleaving are not reset.
0 registrationSideGenerationScan :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (ordinal : Nat) -> (index : RegistrationIndexState name) ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) -> (finalIndex : RegistrationIndexState name) ->
  RegistrationSideScan nameEq ordinal index trace finalIndex ->
  (finalOrdinal : Nat ** GenerationTraceScan nameEq ordinal (indexedLiveGenerations index)
    trace finalOrdinal (indexedLiveGenerations finalIndex))
registrationSideGenerationScan name key world error value nameEq ordinal index trace finalIndex scan =
  case scan of
    RegistrationSideScanEnd => (ordinal ** GenerationTraceScanEnd)
    RegistrationSideScanNonRegistration action transition rest actionExact nonRegistration tail =>
      case registrationSideGenerationScan name key world error value nameEq (S ordinal)
        (advanceRegistrationIndex @{nameEq} ordinal action index) rest finalIndex tail of
        (finalOrdinal ** later) =>
          (finalOrdinal ** GenerationTraceScanStep transition rest
            (replace {p = \live => GenerationTraceScan nameEq (S ordinal) live rest finalOrdinal (indexedLiveGenerations finalIndex)}
              (trans (registrationIndexLiveAdvance name key world error value nameEq ordinal action index)
                (cong (\chosen => advanceGenerationEnvironment @{nameEq} ordinal chosen (indexedLiveGenerations index)) (sym actionExact))) later))
    RegistrationSideScanDeleted {child} {parent} {component} transition rest actionExact deleted tail =>
      case registrationSideGenerationScan name key world error value nameEq (S ordinal)
        (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index) rest finalIndex tail of
        (finalOrdinal ** later) =>
          (finalOrdinal ** GenerationTraceScanStep transition rest
            (replace {p = \live => GenerationTraceScan nameEq (S ordinal) live rest finalOrdinal (indexedLiveGenerations finalIndex)}
              (trans (registrationIndexLiveAdvance name key world error value nameEq ordinal (OInsert child (ChildOf parent) component) index)
                (cong (\chosen => advanceGenerationEnvironment @{nameEq} ordinal chosen (indexedLiveGenerations index)) (sym actionExact))) later))
    RegistrationSideScanSurviving {child} {parent} {component} transition rest actionExact surviving tail =>
      case index of
        MkRegistrationIndexState live activations counts deleted =>
          case registrationSideGenerationScan name key world error value nameEq (S ordinal)
            (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent component (MkRegistrationIndexState live activations counts deleted))
            rest finalIndex tail of
            (finalOrdinal ** later) =>
              (finalOrdinal ** GenerationTraceScanStep transition rest
                (replace {p = \observed => GenerationTraceScan nameEq (S ordinal) observed rest finalOrdinal (indexedLiveGenerations finalIndex)}
                  (trans (registrationSurvivingLiveObserved name key world error value nameEq ordinal child parent component live activations counts deleted
                    (lookupParentActivation @{nameEq} parent activations) Refl)
                    (cong (\chosen => advanceGenerationEnvironment @{nameEq} ordinal chosen live) (sym actionExact))) later))

||| The LEFT accepted scanner itself authenticates its precise current birth.
||| No caller-chosen occurrence, component, ordinal, or fresh scanner is input.
export
0 acceptedLeftCurrentBirth :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations registrations) = Just generation) ->
  CurrentGenerationBirth name key world error value left selected generation
acceptedLeftCurrentBirth name key world error value nameEq left right renaming registrations selected generation current =
  case registrationSideGenerationScan name key world error value nameEq Z emptyRegistrationIndex
    left (leftFinalIndex registrations) (leftRegistrationSideScan (generationTraceCorrespondence registrations)) of
    (finalOrdinal ** scan) => currentBirthFromGenerationScan name key world error value nameEq left
      finalOrdinal (leftFinalGenerations registrations) scan selected generation current

||| The RIGHT accepted scanner supplies the symmetric authenticated birth.
export
0 acceptedRightCurrentBirth :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected (rightFinalGenerations registrations) = Just generation) ->
  CurrentGenerationBirth name key world error value right selected generation
acceptedRightCurrentBirth name key world error value nameEq left right renaming registrations selected generation current =
  case registrationSideGenerationScan name key world error value nameEq Z emptyRegistrationIndex
    right (rightFinalIndex registrations) (rightRegistrationSideScan (generationTraceCorrespondence registrations)) of
    (finalOrdinal ** scan) => currentBirthFromGenerationScan name key world error value nameEq right
      finalOrdinal (rightFinalGenerations registrations) scan selected generation current

||| Exact LEFT endpoint component/birth/stamp authentication from sealed scan
||| and actual endpoint lookup. Both births are producer-obtained before unique.
export
0 acceptedLeftEndpointCurrentBirth :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  (bindings (registry leftFirst) = []) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations registrations) = Just generation) ->
  (observed : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry leftFinal) = Just observed) ->
  (parent : Parent name ** birth : LocatedActionOccurrence (OInsert selected parent (fiberComponent observed)) left **
    generation = MkRegistrationGeneration selected (locatedActionOrdinal birth))
acceptedLeftEndpointCurrentBirth name key world error value nameEq keyEq left right renaming registrations aligned empty unique selected generation current observed found =
  currentBirthAtPrefixComponent name key world error value nameEq keyEq left left NoTransitions
    (currentBirthTraceAppendEmpty name key world error value left) aligned empty unique selected generation
    (acceptedLeftCurrentBirth name key world error value nameEq left right renaming registrations selected generation current) observed found

||| Symmetric RIGHT endpoint authentication; uniqueness is original-trace local.
export
0 acceptedRightEndpointCurrentBirth :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (bindings (registry rightFirst) = []) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected (rightFinalGenerations registrations) = Just generation) ->
  (observed : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry rightFinal) = Just observed) ->
  (parent : Parent name ** birth : LocatedActionOccurrence (OInsert selected parent (fiberComponent observed)) right **
    generation = MkRegistrationGeneration selected (locatedActionOrdinal birth))
acceptedRightEndpointCurrentBirth name key world error value nameEq keyEq left right renaming registrations aligned empty unique selected generation current observed found =
  currentBirthAtPrefixComponent name key world error value nameEq keyEq right right NoTransitions
    (currentBirthTraceAppendEmpty name key world error value right) aligned empty unique selected generation
    (acceptedRightCurrentBirth name key world error value nameEq left right renaming registrations selected generation current) observed found

export
0 acceptedLeftEndpointCurrent :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  AlignedTransitions name key world error value nameEq keyEq left -> (bindings (registry leftFirst) = []) ->
  (selected : name) -> (observed : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry leftFinal) = Just observed) ->
  (generation : RegistrationGeneration name ** lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations registrations) = Just generation)
acceptedLeftEndpointCurrent name key world error value nameEq keyEq left right renaming registrations aligned empty selected observed found =
  case registrationSideGenerationScan name key world error value nameEq Z emptyRegistrationIndex
    left (leftFinalIndex registrations) (leftRegistrationSideScan (generationTraceCorrespondence registrations)) of
    (finalOrdinal ** scan) => currentDomainFromEmptyScan name key world error value nameEq keyEq left finalOrdinal
      (leftFinalGenerations registrations) scan aligned empty selected observed found

export
0 acceptedRightEndpointCurrent :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  AlignedTransitions name key world error value nameEq keyEq right -> (bindings (registry rightFirst) = []) ->
  (selected : name) -> (observed : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
    @{nameEq} selected (registry rightFinal) = Just observed) ->
  (generation : RegistrationGeneration name ** lookupCurrentGeneration @{nameEq} selected (rightFinalGenerations registrations) = Just generation)
acceptedRightEndpointCurrent name key world error value nameEq keyEq left right renaming registrations aligned empty selected observed found =
  case registrationSideGenerationScan name key world error value nameEq Z emptyRegistrationIndex
    right (rightFinalIndex registrations) (rightRegistrationSideScan (generationTraceCorrespondence registrations)) of
    (finalOrdinal ** scan) => currentDomainFromEmptyScan name key world error value nameEq keyEq right finalOrdinal
      (rightFinalGenerations registrations) scan aligned empty selected observed found

export
0 acceptedLeftCurrentFiber :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations registrations) = Just generation) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry leftFinal) = Just fiber)
acceptedLeftCurrentFiber name key world error value nameEq keyEq left right renaming registrations aligned selected generation current =
  case registrationSideGenerationScan name key world error value nameEq Z emptyRegistrationIndex
    left (leftFinalIndex registrations) (leftRegistrationSideScan (generationTraceCorrespondence registrations)) of
    (finalOrdinal ** scan) => currentFiberFromEmptyScan name key world error value nameEq keyEq left finalOrdinal
      (leftFinalGenerations registrations) scan aligned selected generation current

export
0 acceptedRightCurrentFiber :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  (selected : name) -> (generation : RegistrationGeneration name) ->
  (lookupCurrentGeneration @{nameEq} selected (rightFinalGenerations registrations) = Just generation) ->
  (fiber : Fiber name key value world error **
    lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error}
      @{nameEq} selected (registry rightFinal) = Just fiber)
acceptedRightCurrentFiber name key world error value nameEq keyEq left right renaming registrations aligned selected generation current =
  case registrationSideGenerationScan name key world error value nameEq Z emptyRegistrationIndex
    right (rightFinalIndex registrations) (rightRegistrationSideScan (generationTraceCorrespondence registrations)) of
    (finalOrdinal ** scan) => currentFiberFromEmptyScan name key world error value nameEq keyEq right finalOrdinal
      (rightFinalGenerations registrations) scan aligned selected generation current

||| Full forward DOMAIN bridge from endpoint support: both exact accepted
||| current lookups, the same generation bijection, and the actual right fiber.
||| This deliberately does not assert destination support or component equality.
export
0 acceptedSupportedForwardDomain :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right -> (bindings (registry initial) = []) ->
  (selected : name) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected leftFinal = True) ->
  (leftGeneration : RegistrationGeneration name ** rightGeneration : RegistrationGeneration name **
    rightFiber : Fiber name key value world error **
    (lookupCurrentGeneration @{nameEq} selected (leftFinalGenerations (generatedRegistrationTree sameInputs)) = Just leftGeneration,
     lookupCurrentGeneration @{nameEq} (renameForward (currentNameBijection (endpointRenaming sameInputs)) selected)
       (rightFinalGenerations (generatedRegistrationTree sameInputs)) = Just rightGeneration,
     generationForward (generatedGenerationBijection sameInputs) leftGeneration = rightGeneration,
     lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq}
       (renameForward (currentNameBijection (endpointRenaming sameInputs)) selected) (registry rightFinal) = Just rightFiber))
acceptedSupportedForwardDomain name key world error value nameEq keyEq {leftFinal} left right sameInputs leftAligned rightAligned empty selected supported =
  case computedSupportPresent name key world error value nameEq keyEq leftFinal selected supported of
    (leftFiber ** leftFound) => case acceptedLeftEndpointCurrent name key world error value nameEq keyEq left right
      (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs) leftAligned empty selected leftFiber leftFound of
      (leftGeneration ** leftCurrent) => case leftCurrentGenerationMapped (endpointRenaming sameInputs) selected leftGeneration leftCurrent of
        Left vestigial => case trans (sym supported) (vestigialUnsupported vestigial) of Refl impossible
        Right (rightGeneration ** (mapped, rightCurrent)) =>
          case acceptedRightCurrentFiber name key world error value nameEq keyEq left right
            (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs) rightAligned
            (renameForward (currentNameBijection (endpointRenaming sameInputs)) selected) rightGeneration rightCurrent of
            (rightFiber ** rightFound) => (leftGeneration ** rightGeneration ** rightFiber ** (leftCurrent, rightCurrent, mapped, rightFound))

||| Symmetric backward DOMAIN bridge; support truth is not conflated with
||| registry presence or merely generation-name equality.
export
0 acceptedSupportedBackwardDomain :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right -> (bindings (registry initial) = []) ->
  (selected : name) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected rightFinal = True) ->
  (rightGeneration : RegistrationGeneration name ** leftGeneration : RegistrationGeneration name **
    leftFiber : Fiber name key value world error **
    (lookupCurrentGeneration @{nameEq} selected (rightFinalGenerations (generatedRegistrationTree sameInputs)) = Just rightGeneration,
     lookupCurrentGeneration @{nameEq} (renameBackward (currentNameBijection (endpointRenaming sameInputs)) selected)
       (leftFinalGenerations (generatedRegistrationTree sameInputs)) = Just leftGeneration,
     generationBackward (generatedGenerationBijection sameInputs) rightGeneration = leftGeneration,
     lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq}
       (renameBackward (currentNameBijection (endpointRenaming sameInputs)) selected) (registry leftFinal) = Just leftFiber))
acceptedSupportedBackwardDomain name key world error value nameEq keyEq {rightFinal} left right sameInputs leftAligned rightAligned empty selected supported =
  case computedSupportPresent name key world error value nameEq keyEq rightFinal selected supported of
    (rightFiber ** rightFound) => case acceptedRightEndpointCurrent name key world error value nameEq keyEq left right
      (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs) rightAligned empty selected rightFiber rightFound of
      (rightGeneration ** rightCurrent) => case rightCurrentGenerationMapped (endpointRenaming sameInputs) selected rightGeneration rightCurrent of
        Left vestigial => case trans (sym supported) (vestigialUnsupported vestigial) of Refl impossible
        Right (leftGeneration ** (mapped, leftCurrent)) =>
          case acceptedLeftCurrentFiber name key world error value nameEq keyEq left right
            (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs) leftAligned
            (renameBackward (currentNameBijection (endpointRenaming sameInputs)) selected) leftGeneration leftCurrent of
            (leftFiber ** leftFound) => (rightGeneration ** leftGeneration ** leftFiber ** (rightCurrent, leftCurrent, mapped, leftFound))

||| Every member of the actual accepted side fold is an original located birth.
||| This is producer-owned: no caller-chosen event-origin map is accepted.
0 registrationSideFoldBirth :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (ordinal : Nat) ->
  {index, finalIndex : RegistrationIndexState name} ->
  {first, finalState : SystemState name key value world error} ->
  {trace : Transitions first finalState} ->
  {scan : RegistrationSideScan nameEq ordinal index trace finalIndex} ->
  {events : List (RegistrationEvent name key world error value)} ->
  RegistrationSideEventFold scan events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  ScannedRegistrationBirth name key world error value ordinal trace event
registrationSideFoldBirth name key world error value nameEq ordinal
  RegistrationSideEventFoldEnd event member = absurd member
registrationSideFoldBirth name key world error value nameEq ordinal
  (RegistrationSideEventFoldNonRegistration action step rest actionExact notRegistration later) event member =
    scannedRegistrationBirthPrepend name key world error value ordinal step rest event
      (registrationSideFoldBirth name key world error value nameEq (S ordinal) later event member)
registrationSideFoldBirth name key world error value nameEq ordinal
  (RegistrationSideEventFoldDeleted step rest actionExact deleted later) event member =
    scannedRegistrationBirthPrepend name key world error value ordinal step rest event
      (registrationSideFoldBirth name key world error value nameEq (S ordinal) later event member)
registrationSideFoldBirth name key world error value nameEq ordinal
  (RegistrationSideEventFoldSurviving {index} {child} {parent} {component} step rest actionExact surviving later) event member =
    case member of
      Here => scannedRegistrationBirthHead name key world error value nameEq ordinal index child parent component
        step rest actionExact
      There after => scannedRegistrationBirthPrepend name key world error value ordinal step rest event
        (registrationSideFoldBirth name key world error value nameEq (S ordinal) later event after)

||| Membership of an exact occurrence removed by the finite event pairing.
||| This is list bookkeeping only, not endpoint/trace withdrawal evidence.
0 pairingRemovedMember :
  {element : Type} -> {selected : element} -> {source, remainder : List element} ->
  RemoveListOccurrence selected source remainder -> Elem selected source
pairingRemovedMember RemoveListHere = Here
pairingRemovedMember (RemoveListThere later) = There (pairingRemovedMember later)

||| A member is either this exact paired event or remains in the residual list.
0 pairingClassifyMember :
  {element : Type} -> {removed, selected : element} -> {source, remainder : List element} ->
  RemoveListOccurrence removed source remainder -> Elem selected source ->
  Either (selected = removed) (Elem selected remainder)
pairingClassifyMember RemoveListHere Here = Left Refl
pairingClassifyMember RemoveListHere (There later) = Right later
pairingClassifyMember (RemoveListThere removal) Here = Right Here
pairingClassifyMember (RemoveListThere removal) (There later) =
  case pairingClassifyMember removal later of
    Left same => Left same
    Right kept => Right (There kept)

||| Embed a remaining event occurrence in the original pairing domain.
0 pairingEmbedRemainingMember :
  {element : Type} -> {removed, selected : element} -> {source, remainder : List element} ->
  RemoveListOccurrence removed source remainder -> Elem selected remainder -> Elem selected source
pairingEmbedRemainingMember RemoveListHere member = There member
pairingEmbedRemainingMember (RemoveListThere removal) Here = Here
pairingEmbedRemainingMember (RemoveListThere removal) (There member) =
  There (pairingEmbedRemainingMember removal member)

||| Both domain directions of the ACTUAL finite event pairing, with its match.
0 registrationPairingDomains :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {renaming : RegistrationGenerationBijection name} ->
  {leftEvents, rightEvents : List (RegistrationEvent name key world error value)} ->
  RegistrationPairing renaming leftEvents rightEvents ->
  ( (event : RegistrationEvent name key world error value) -> Elem event leftEvents ->
      (paired : RegistrationEvent name key world error value **
        (Elem paired rightEvents, RegistrationEventMatch renaming event paired))
  , (event : RegistrationEvent name key world error value) -> Elem event rightEvents ->
      (paired : RegistrationEvent name key world error value **
        (Elem paired leftEvents, RegistrationEventMatch renaming paired event)))
registrationPairingDomains RegistrationPairingEnd =
  (\event, member => absurd member, \event, member => absurd member)
registrationPairingDomains
  (RegistrationPairingStep {leftEvent} {rightEvent} matched leftRemoval rightRemoval later) =
    ( (\event, member => case pairingClassifyMember leftRemoval member of
        Left same => case same of
          Refl => (rightEvent ** (pairingRemovedMember rightRemoval, matched))
        Right kept => case fst (registrationPairingDomains later) event kept of
          (paired ** (present, exactMatch)) =>
            (paired ** (pairingEmbedRemainingMember rightRemoval present, exactMatch)))
    , (\event, member => case pairingClassifyMember rightRemoval member of
        Left same => case same of
          Refl => (leftEvent ** (pairingRemovedMember leftRemoval, matched))
        Right kept => case snd (registrationPairingDomains later) event kept of
          (paired ** (present, exactMatch)) =>
            (paired ** (pairingEmbedRemainingMember leftRemoval present, exactMatch))))

||| Explicit owned projection boundary, shared by child and parent metadata.
0 authenticatedMatchingFromProjection :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  {leftResultIndex, rightResultIndex : RegistrationIndexState name} ->
  AlignedFiniteRegistrationProjection nameEq renaming Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) left leftResultIndex Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) right rightResultIndex [] [] ->
  AuthenticatedRegistrationMatching name key world error value renaming left right
authenticatedMatchingFromProjection name key world error value nameEq left right renaming projection =
  case projection of
    MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents rightEvents planFold leftFold rightFold =>
      MkAuthenticatedRegistrationMatching leftEvents rightEvents
        (registrationSideFoldBirth name key world error value nameEq Z leftFold)
        (registrationSideFoldBirth name key world error value nameEq Z rightFold)
        (fst (registrationPairingDomains (matchingPlanPairing planFold)))
        (snd (registrationPairingDomains (matchingPlanPairing planFold)))

||| Authenticate the sealed accepted scanner's own event domains and matches.
||| No endpoint support/order equality or O20 capital is consumed.
export
0 acceptedAuthenticatedRegistrationMatching :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  RegistrationCorrespondenceByGeneration nameEq renaming left right ->
  AuthenticatedRegistrationMatching name key world error value renaming left right
acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right renaming registrations =
  authenticatedMatchingFromProjection name key world error value nameEq left right renaming
    (alignFiniteRegistrationProjection (generationTraceCorrespondence registrations))


||| Authenticate the parent generation AT each real retained event's birth.
||| No assertion that the historical parent stamp is endpoint-current is made.
0 registrationSideFoldParentBirth :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {initial, finalState, first, last : SystemState name key value world error} ->
  (global : Transitions initial finalState) -> (segment : Transitions first last) ->
  (ordinal : Nat) -> (index : RegistrationIndexState name) ->
  {finalIndex : RegistrationIndexState name} ->
  {scan : RegistrationSideScan nameEq ordinal index segment finalIndex} ->
  {events : List (RegistrationEvent name key world error value)} ->
  RegistrationSideEventFold scan events ->
  (embedding : (action : Action name key value world error) -> LocatedActionOccurrence action segment -> LocatedActionOccurrence action global) ->
  ((action : Action name key value world error) -> (occurrence : LocatedActionOccurrence action segment) ->
    locatedActionOrdinal (embedding action occurrence) = ordinal + locatedActionOrdinal occurrence) ->
  RegistrationIndexBirths name key world error value global index ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (activation : RegistrationActivation name) -> eventParentActivation event = Just activation ->
  CurrentGenerationBirth name key world error value global (eventParent event) (activationParentGeneration activation)
registrationSideFoldParentBirth name key world error value nameEq global segment ordinal index fold embedding embeddingExact births event member activation present =
  case fold of
    RegistrationSideEventFoldEnd => absurd member
    RegistrationSideEventFoldNonRegistration action step rest actionExact notRegistration later =>
      registrationSideFoldParentBirth name key world error value nameEq global rest (S ordinal)
        (advanceRegistrationIndex @{nameEq} ordinal action index) later
        (\wanted, occurrence => embedding wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
        (\wanted, occurrence => trans (embeddingExact wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
              (trans (cong (ordinal +) (currentBirthPrependOrdinal name key world error value step rest wanted occurrence))
                (sym (plusSuccRightSucc ordinal (locatedActionOrdinal occurrence)))))
        (registrationIndexBirthAction name key world error value nameEq global ordinal action index (embedding action (MkLocatedActionOccurrence _ _ NoTransitions step rest actionExact Refl)) (trans (embeddingExact action (MkLocatedActionOccurrence _ _ NoTransitions step rest actionExact Refl)) (plusZeroRightNeutral ordinal)) births)
        event member activation present
    RegistrationSideEventFoldDeleted {child} {parent} {component} step rest actionExact deleted later =>
      registrationSideFoldParentBirth name key world error value nameEq global rest (S ordinal)
        (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index) later
        (\wanted, occurrence => embedding wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
        (\wanted, occurrence => trans (embeddingExact wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
              (trans (cong (ordinal +) (currentBirthPrependOrdinal name key world error value step rest wanted occurrence))
                (sym (plusSuccRightSucc ordinal (locatedActionOrdinal occurrence)))))
        (registrationIndexBirthsRetarget name key world error value global
          (advanceRegistrationIndex @{nameEq} ordinal (OInsert child (ChildOf parent) component) index)
          (advanceDeletedRegistrationIndex @{nameEq} ordinal child parent component index) Refl Refl
          (registrationIndexBirthAction name key world error value nameEq global ordinal (OInsert child (ChildOf parent) component) index (embedding (OInsert child (ChildOf parent) component) (MkLocatedActionOccurrence _ _ NoTransitions step rest actionExact Refl)) (trans (embeddingExact (OInsert child (ChildOf parent) component) (MkLocatedActionOccurrence _ _ NoTransitions step rest actionExact Refl)) (plusZeroRightNeutral ordinal)) births))
        event member activation present
    RegistrationSideEventFoldSurviving {child} {parent} {component} step rest actionExact surviving later =>
      case member of
        Here => registrationEventParentBirthHead name key world error value nameEq global ordinal index child parent component births activation present
        There after => case index of
          MkRegistrationIndexState live activations counts discarded =>
            registrationSideFoldParentBirth name key world error value nameEq global rest (S ordinal)
              (advanceSurvivingRegistrationIndex @{nameEq} ordinal child parent component (MkRegistrationIndexState live activations counts discarded)) later
              (\wanted, occurrence => embedding wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
              (\wanted, occurrence => trans (embeddingExact wanted (currentBirthPrependLocation name key world error value step rest wanted occurrence))
              (trans (cong (ordinal +) (currentBirthPrependOrdinal name key world error value step rest wanted occurrence))
                (sym (plusSuccRightSucc ordinal (locatedActionOrdinal occurrence)))))
              (registrationSurvivingBirthsObserved name key world error value nameEq global ordinal child parent component
                live activations counts discarded (embedding (OInsert child (ChildOf parent) component) (MkLocatedActionOccurrence _ _ NoTransitions step rest actionExact Refl)) (trans (embeddingExact (OInsert child (ChildOf parent) component) (MkLocatedActionOccurrence _ _ NoTransitions step rest actionExact Refl)) (plusZeroRightNeutral ordinal)) births
                (lookupParentActivation @{nameEq} parent activations) Refl)
              event after activation present

0 projectionLeftParentBirth :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  {leftResultIndex, rightResultIndex : RegistrationIndexState name} ->
  (projection : AlignedFiniteRegistrationProjection nameEq renaming Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) left leftResultIndex Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) right rightResultIndex [] []) ->
  (event : RegistrationEvent name key world error value) ->
  Elem event (leftScannedEvents (authenticatedMatchingFromProjection name key world error value nameEq left right renaming projection)) ->
  (activation : RegistrationActivation name) -> eventParentActivation event = Just activation ->
  CurrentGenerationBirth name key world error value left (eventParent event) (activationParentGeneration activation)
projectionLeftParentBirth name key world error value nameEq left right renaming projection event member activation present =
  case projection of
    MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents rightEvents planFold leftFold rightFold =>
      registrationSideFoldParentBirth name key world error value nameEq left left Z
        (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) leftFold
        (\action, occurrence => occurrence) (\action, occurrence => Refl)
        (MkRegistrationIndexBirths (\selected, generation, impossibleMember => absurd impossibleMember)
          (\selected, parentActivation, impossibleMember => absurd impossibleMember))
        event member activation present

0 projectionRightParentBirth :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  {leftResultIndex, rightResultIndex : RegistrationIndexState name} ->
  (projection : AlignedFiniteRegistrationProjection nameEq renaming Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) left leftResultIndex Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) right rightResultIndex [] []) ->
  (event : RegistrationEvent name key world error value) ->
  Elem event (rightScannedEvents (authenticatedMatchingFromProjection name key world error value nameEq left right renaming projection)) ->
  (activation : RegistrationActivation name) -> eventParentActivation event = Just activation ->
  CurrentGenerationBirth name key world error value right (eventParent event) (activationParentGeneration activation)
projectionRightParentBirth name key world error value nameEq left right renaming projection event member activation present =
  case projection of
    MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents rightEvents planFold leftFold rightFold =>
      registrationSideFoldParentBirth name key world error value nameEq right right Z
        (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) rightFold
        (\action, occurrence => occurrence) (\action, occurrence => Refl)
        (MkRegistrationIndexBirths (\selected, generation, impossibleMember => absurd impossibleMember)
          (\selected, parentActivation, impossibleMember => absurd impossibleMember))
        event member activation present

||| The accepted LEFT event's parent generation has its own genuine ORIGINAL
||| insertion birth. An activation record is not accepted as a name-only stamp.
export
0 acceptedLeftEventParentBirth :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  (event : RegistrationEvent name key world error value) ->
  Elem event (leftScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right renaming registrations)) ->
  (activation : RegistrationActivation name) -> eventParentActivation event = Just activation ->
  CurrentGenerationBirth name key world error value left (eventParent event) (activationParentGeneration activation)
acceptedLeftEventParentBirth name key world error value nameEq left right renaming registrations event member activation present =
  projectionLeftParentBirth name key world error value nameEq left right renaming
    (alignFiniteRegistrationProjection (generationTraceCorrespondence registrations)) event member activation present

||| Symmetric genuine original parent-birth authentication for accepted right events.
export
0 acceptedRightEventParentBirth :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  (event : RegistrationEvent name key world error value) ->
  Elem event (rightScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right renaming registrations)) ->
  (activation : RegistrationActivation name) -> eventParentActivation event = Just activation ->
  CurrentGenerationBirth name key world error value right (eventParent event) (activationParentGeneration activation)
acceptedRightEventParentBirth name key world error value nameEq left right renaming registrations event member activation present =
  projectionRightParentBirth name key world error value nameEq left right renaming
    (alignFiniteRegistrationProjection (generationTraceCorrespondence registrations)) event member activation present

||| Exhaustive original-birth coverage by the OWNED side fold, including its
||| explicit closing alternative. No destination support is assumed or claimed.
0 registrationSideFoldCoverage :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  (ordinal : Nat) -> (index : RegistrationIndexState name) ->
  {first, finalState : SystemState name key value world error} ->
  (segment : Transitions first finalState) ->
  {finalIndex : RegistrationIndexState name} ->
  {scan : RegistrationSideScan nameEq ordinal index segment finalIndex} ->
  {events : List (RegistrationEvent name key world error value)} ->
  RegistrationSideEventFold scan events ->
  (selected, parent : name) -> (component : Component key value world error) -> (position : Nat) ->
  (rawClosingActionAt name key world error value position segment = Just (OInsert selected (ChildOf parent) component)) ->
  ClassifiedGeneratedBirth name key world error value ordinal segment events selected
registrationSideFoldCoverage name key world error value nameEq ordinal index _
  RegistrationSideEventFoldEnd selected parent component position observed = case observed of Refl impossible
registrationSideFoldCoverage name key world error value nameEq ordinal index _
  (RegistrationSideEventFoldNonRegistration action step rest exact notRegistration later)
  selected parent component Z observed =
    case trans (sym (cong isGeneratedRegistrationAction
      (trans (sym exact) (coveredHeadActionObserved name key world error value step rest
        (OInsert selected (ChildOf parent) component) observed)))) notRegistration of Refl impossible
registrationSideFoldCoverage name key world error value nameEq ordinal index _
  (RegistrationSideEventFoldNonRegistration {events} action step rest exact notRegistration later)
  selected parent component (S position) observed =
    classifiedBirthPrepend name key world error value ordinal step rest events events (\event, member => member) selected
      (registrationSideFoldCoverage name key world error value nameEq (S ordinal)
        (advanceRegistrationIndex @{nameEq} ordinal action index) rest later selected parent component position observed)
registrationSideFoldCoverage name key world error value nameEq ordinal index _
  (RegistrationSideEventFoldDeleted {child = actualChild} {parent = actualParent} {component = actualComponent} {events}
    step rest exact deleted later) selected parent component Z observed =
    replace {p = ClassifiedGeneratedBirth name key world error value ordinal (MoreTransitions step rest) events}
      (cong actionOwner (trans (sym exact) (coveredHeadActionObserved name key world error value step rest
        (OInsert selected (ChildOf parent) component) observed)))
      (classifiedBirthHead name key world error value nameEq ordinal index actualChild actualParent actualComponent
        step rest exact events (Right deleted))
registrationSideFoldCoverage name key world error value nameEq ordinal index _
  (RegistrationSideEventFoldDeleted {child = actualChild} {parent = actualParent} {component = actualComponent} {events}
    step rest exact deleted later) selected parent component (S position) observed =
    classifiedBirthPrepend name key world error value ordinal step rest events events (\event, member => member) selected
      (registrationSideFoldCoverage name key world error value nameEq (S ordinal)
        (advanceDeletedRegistrationIndex @{nameEq} ordinal actualChild actualParent actualComponent index)
        rest later selected parent component position observed)
registrationSideFoldCoverage name key world error value nameEq ordinal index _
  (RegistrationSideEventFoldSurviving {child = actualChild} {parent = actualParent} {component = actualComponent} {events}
    step rest exact surviving later) selected parent component Z observed =
    replace {p = ClassifiedGeneratedBirth name key world error value ordinal (MoreTransitions step rest)
      (registrationEventAt @{nameEq} ordinal index actualChild actualParent actualComponent :: events)}
      (cong actionOwner (trans (sym exact) (coveredHeadActionObserved name key world error value step rest
        (OInsert selected (ChildOf parent) component) observed)))
      (classifiedBirthHead name key world error value nameEq ordinal index actualChild actualParent actualComponent
        step rest exact (registrationEventAt @{nameEq} ordinal index actualChild actualParent actualComponent :: events) (Left Here))
registrationSideFoldCoverage name key world error value nameEq ordinal index _
  (RegistrationSideEventFoldSurviving {child = actualChild} {parent = actualParent} {component = actualComponent} {events}
    step rest exact surviving later) selected parent component (S position) observed =
    classifiedBirthPrepend name key world error value ordinal step rest events
      (registrationEventAt @{nameEq} ordinal index actualChild actualParent actualComponent :: events)
      (\event, member => There member) selected
      (registrationSideFoldCoverage name key world error value nameEq (S ordinal)
        (advanceSurvivingRegistrationIndex @{nameEq} ordinal actualChild actualParent actualComponent index)
        rest later selected parent component position observed)

0 projectionLeftBirthCoverage :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  {leftResultIndex, rightResultIndex : RegistrationIndexState name} ->
  (projection : AlignedFiniteRegistrationProjection nameEq renaming Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) left leftResultIndex Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) right rightResultIndex [] []) ->
  (selected, parent : name) -> (component : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert selected (ChildOf parent) component) left) ->
  ClassifiedGeneratedBirth name key world error value Z left
    (leftScannedEvents (authenticatedMatchingFromProjection name key world error value nameEq left right renaming projection)) selected
projectionLeftBirthCoverage name key world error value nameEq left right renaming
  (MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents rightEvents planFold leftFold rightFold)
  selected parent component birth =
    registrationSideFoldCoverage name key world error value nameEq Z emptyRegistrationIndex left leftFold
      selected parent component (locatedActionOrdinal birth)
      (rawClosingActionAtLocated name key world error value left (OInsert selected (ChildOf parent) component) birth)

0 projectionRightBirthCoverage :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  {leftResultIndex, rightResultIndex : RegistrationIndexState name} ->
  (projection : AlignedFiniteRegistrationProjection nameEq renaming Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) left leftResultIndex Z
    (the (RegistrationIndexState name) DGamma.CP3.emptyRegistrationIndex) right rightResultIndex [] []) ->
  (selected, parent : name) -> (component : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert selected (ChildOf parent) component) right) ->
  ClassifiedGeneratedBirth name key world error value Z right
    (rightScannedEvents (authenticatedMatchingFromProjection name key world error value nameEq left right renaming projection)) selected
projectionRightBirthCoverage name key world error value nameEq left right renaming
  (MkAlignedFiniteRegistrationProjection plan leftScan rightScan leftEvents rightEvents planFold leftFold rightFold)
  selected parent component birth =
    registrationSideFoldCoverage name key world error value nameEq Z emptyRegistrationIndex right rightFold
      selected parent component (locatedActionOrdinal birth)
      (rawClosingActionAtLocated name key world error value right (OInsert selected (ChildOf parent) component) birth)

||| Every actual left generated birth is covered by the ACCEPTED scanner's
||| retained domain or its authentic closing classification. Not support truth.
export
0 acceptedLeftBirthCoverage :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  (selected, parent : name) -> (component : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert selected (ChildOf parent) component) left) ->
  ClassifiedGeneratedBirth name key world error value Z left
    (leftScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right renaming registrations)) selected
acceptedLeftBirthCoverage name key world error value nameEq left right renaming registrations selected parent component birth =
  projectionLeftBirthCoverage name key world error value nameEq left right renaming
    (alignFiniteRegistrationProjection (generationTraceCorrespondence registrations)) selected parent component birth

||| Symmetric coverage, retaining the same owned right event list.
export
0 acceptedRightBirthCoverage :
  (name, key, world, error : Type) -> (value : key -> Type) -> (nameEq : DecEq name) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  (selected, parent : name) -> (component : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert selected (ChildOf parent) component) right) ->
  ClassifiedGeneratedBirth name key world error value Z right
    (rightScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right renaming registrations)) selected
acceptedRightBirthCoverage name key world error value nameEq left right renaming registrations selected parent component birth =
  projectionRightBirthCoverage name key world error value nameEq left right renaming
    (alignFiniteRegistrationProjection (generationTraceCorrespondence registrations)) selected parent component birth

||| ALL supported generated left endpoint names belong to the exact accepted
||| retained-event list. The authentic original birth is derived from lookup.
export
0 acceptedSupportedGeneratedLeftCoverage :
  (name, key, world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  AlignedTransitions name key world error value nameEq keyEq left -> RegistrationDiscipline protocol nameEq left ->
  (bindings (registry leftFirst) = []) -> UniqueRawNameInsertions name key world error value nameEq keyEq left ->
  (selected : name) -> (fiber : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} selected (registry leftFinal) = Just fiber) ->
  (parent : name) -> (fiberParent fiber = ChildOf parent) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected leftFinal = True) ->
  (event : RegistrationEvent name key world error value **
    (Elem event (leftScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right renaming registrations)),
     eventChild event = selected))
acceptedSupportedGeneratedLeftCoverage name key world error value nameEq keyEq protocol left right renaming registrations
  aligned discipline empty unique selected fiber found parent parentExact supported =
    supportedClassifiedBirthRetained name key world error value nameEq keyEq protocol left aligned discipline empty unique
      (leftScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right renaming registrations))
      selected fiber found supported
      (acceptedLeftBirthCoverage name key world error value nameEq left right renaming registrations selected parent (fiberComponent fiber)
        (replace {p = \owner => LocatedActionOccurrence (OInsert selected owner (fiberComponent fiber)) left} parentExact
          (rawMetadataBirthAtPrefix name key world error value nameEq keyEq left left NoTransitions
            (currentBirthTraceAppendEmpty name key world error value left) aligned empty selected fiber found)))

||| ALL supported generated right endpoint names belong to its own exact list.
export
0 acceptedSupportedGeneratedRightCoverage :
  (name, key,world, error : Type) -> (value : key -> Type) ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {leftFirst, leftFinal, rightFirst, rightFinal : SystemState name key value world error} ->
  (left : Transitions leftFirst leftFinal) -> (right : Transitions rightFirst rightFinal) ->
  (renaming : RegistrationGenerationBijection name) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq renaming left right) ->
  AlignedTransitions name key world error value nameEq keyEq right -> RegistrationDiscipline protocol nameEq right ->
  (bindings (registry rightFirst) = []) -> UniqueRawNameInsertions name key world error value nameEq keyEq right ->
  (selected : name) -> (fiber : Fiber name key value world error) ->
  (lookupFiber {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} selected (registry rightFinal) = Just fiber) ->
  (parent : name) -> (fiberParent fiber = ChildOf parent) ->
  (isSupported {name = name} {key = key} {value = value} {world = world} {error = error} @{nameEq} @{keyEq} selected rightFinal = True) ->
  (event : RegistrationEvent name key world error value **
    (Elem event (rightScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right renaming registrations)),
     eventChild event = selected))
acceptedSupportedGeneratedRightCoverage name key world error value nameEq keyEq protocol left right renaming registrations
  aligned discipline empty unique selected fiber found parent parentExact supported =
    supportedClassifiedBirthRetained name key world error value nameEq keyEq protocol right aligned discipline empty unique
      (rightScannedEvents (acceptedAuthenticatedRegistrationMatching name key world error value nameEq left right renaming registrations))
      selected fiber found supported
      (acceptedRightBirthCoverage name key world error value nameEq left right renaming registrations selected parent (fiberComponent fiber)
        (replace {p = \owner => LocatedActionOccurrence (OInsert selected owner (fiberComponent fiber)) right} parentExact
          (rawMetadataBirthAtPrefix name key world error value nameEq keyEq right right NoTransitions
            (currentBirthTraceAppendEmpty name key world error value right) aligned empty selected fiber found)))

||| Replay only compares surviving entries. If two original entries at mapped
||| names were both withdrawn but at least one still has a child, Lemma 57
||| cannot excuse the pair: the original registrations must have matching
||| components and parent names under the Lemma 56 bijection. This contract
||| concerns exact original birth occurrences, not endpoint control equality.
public export
0 ClosingBirthMetadataAligned :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (renaming : NameBijection name) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (leftDeleted, rightDeleted : List (RegistrationGeneration name)) -> Type
ClosingBirthMetadataAligned {name} {key} {world} {error} {value}
  nameEq renaming {leftFinal} {rightFinal} left right leftDeleted rightDeleted =
  (actor, leftParent, rightParent : name) ->
  (leftComponent, rightComponent : Component key value world error) ->
  (leftBirth : LocatedGeneratedRegistration actor leftParent leftComponent left) ->
  (rightBirth : LocatedGeneratedRegistration (renameForward renaming actor)
    rightParent rightComponent right) ->
  Elem (registrationGeneration leftBirth) leftDeleted ->
  Elem (registrationGeneration rightBirth) rightDeleted ->
  (leftFiber, rightFiber : Fiber name key value world error) ->
  lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal) = Just leftFiber ->
  lookupFiber {name} {key} {world} {error} {value} @{nameEq} (renameForward renaming actor)
    (registry rightFinal) = Just rightFiber ->
  Either (hasChild {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal) = True)
    (hasChild {name} {key} {world} {error} {value} @{nameEq} (renameForward renaming actor)
      (registry rightFinal) = True) ->
  (renameForward renaming leftParent = rightParent, leftComponent = rightComponent)

0 closingRegistrationAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} ->
  {trace : Transitions initial finalState} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component trace) ->
  (occurrence : LocatedActionOccurrence (OInsert actor (ChildOf parent) component) trace **
    locatedRegistrationGeneration occurrence = registrationGeneration birth)
closingRegistrationAction (MkLocatedGeneratedRegistration before afterState pre edge post exact split) =
  (MkLocatedActionOccurrence before afterState pre edge post exact split ** Refl)

||| Follow a withdrawn original birth to the actual original endpoint row.
||| Uniqueness is local to this trace, and the current stamp comes from the
||| accepted scanner rather than from canonical absence.
0 closingRegistrationReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  bindings (registry initial) = [] ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  (actor, parent : name) -> (component : Component key value world error) ->
  (birth : LocatedGeneratedRegistration actor parent component trace) ->
  {current : RegistrationGeneration name} ->
  (authenticated : CurrentGenerationBirth name key world error value trace actor current) ->
  (fiber : Fiber name key value world error) ->
  lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry finalState) = Just fiber ->
  (current = registrationGeneration birth,
   (ChildOf parent, component) = (fiberParent fiber, fiberComponent fiber))
closingRegistrationReadback {name} {key} {world} {error} {value} nameEq keyEq
  trace aligned empty unique actor parent component birth authenticated fiber found =
    case closingRegistrationAction birth of
      (occurrence ** stamp) =>
        (trans (currentBirthStampExact authenticated)
          (trans (cong (MkRegistrationGeneration actor)
            (uniqueInsertionPosition unique actor (currentBirthParent authenticated) (ChildOf parent)
              (currentBirthComponent authenticated) component (currentLocatedBirth authenticated) occurrence)) stamp),
         uniqueRawBirthMetadata name key world error value nameEq keyEq trace unique
           actor (ChildOf parent) (fiberParent fiber) component (fiberComponent fiber) occurrence
           (rawMetadataBirthAtPrefix name key world error value nameEq keyEq trace trace NoTransitions
             (currentBirthTraceAppendEmpty name key world error value trace) aligned empty actor fiber found))

||| Corrected O21 boundary.  Scanner classifications remain indexed by the two
||| original canonical schedules, while operational convergence may pass through
||| a noncanonical target actor order.  The source→replay correspondence,
||| relational endpoint quotient, and exact replay→right bridge expose every
||| composition step instead of pretending the replay is another left
||| `CanonicalSchedule`.
public export
0 replayedCanonicalToOriginalEndpointSpike :
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal, replayedLeftFinal :
    SystemState name key value world error} ->
  (leftTrace : Transitions initial leftFinal) ->
  (rightTrace : Transitions initial rightFinal) ->
  (sameInputs : SameOrchestrationModuloGenerated nameEq keyEq leftTrace
    rightTrace) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq leftTrace) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol
    nameEq keyEq rightTrace) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq leftTrace) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq rightTrace) ->
  (0 leftRightGeneratedMatched : GeneratedOrchestrationMatched name key world error value nameEq
    leftTrace rightTrace (generatedGenerationBijection sameInputs)) ->
  AcceptedDeletionScannerCapital name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital rightCapital ->
  (replayedLeftTrace : Transitions initial replayedLeftFinal) ->
  RelationalReplayCorrespondence name key world error value
    (canonicalTrace (canonicalSchedule leftCapital)) replayedLeftTrace ->
  RelationalReplayEndpoint name key world error value nameEq keyEq
    (canonicalFinal (canonicalSchedule leftCapital)) replayedLeftFinal ->
  (replayedOccurrences : ActionRegistrationReplayCorrespondence name key world
    error value (canonicalTrace (canonicalSchedule leftCapital))
      replayedLeftTrace) ->
  ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq
    leftTrace rightTrace sameInputs leftCapital replayedLeftTrace
      replayedOccurrences rightCapital ->
  (0 closingAligned : ClosingBirthMetadataAligned nameEq (expectedBridgeBijection sameInputs)
    leftTrace rightTrace
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule leftCapital)))
    (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq
    keyEq (generatedRegistrationTree sameInputs)
    (currentNameBijection (endpointRenaming sameInputs))
replayedCanonicalToOriginalEndpointSpike {name} {key} {world} {error} {value}
  nameEq keyEq protocol {initial} {leftFinal} {rightFinal} {replayedLeftFinal}
  leftTrace rightTrace sameInputs leftCapital rightCapital leftUnique rightUnique
  generatedMatched scanner replayedTrace correspondence replay occurrences bridge closingAligned =
    MkSystemEquivalentByRenamingModuloVestigial
      (replayedCanonicalOuterAmbientSpike nameEq keyEq
        (endpointEffectsEquivalent (canonicalEndpoint (canonicalSchedule leftCapital))) (replayedEffects replay)
        (replayBridgeAmbient bridge) (endpointEffectsEquivalent (canonicalEndpoint (canonicalSchedule rightCapital))))
      (replayedCanonicalOuterTableSpike nameEq keyEq
        (endpointEffectsEquivalent (canonicalEndpoint (canonicalSchedule leftCapital))) (replayedEffects replay) (expectedBridgeBijection sameInputs)
        (replayBridgeTables bridge) (endpointEffectsEquivalent (canonicalEndpoint (canonicalSchedule rightCapital))))
      (\actor => choose actor (isElem @{nameEq} actor
        (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))))
        (isElem @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))))
  where
    0 absentPair : (actor : name) -> lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor
      (registry leftFinal) = Nothing ->
      lookupFiber {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry rightFinal) = Nothing -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) actor
    absentPair actor absentL absentR = MkEndpointFiberRelatedModuloVestigial
      (Left (renamedAbsentFromEqualitiesSpike (expectedBridgeBijection sameInputs) absentL absentR))

    0 leftOnlyPresent : (actor : name) -> (fiber : Fiber name key value world error) ->
      lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal) = Just fiber ->
        lookupFiber {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry rightFinal) = Nothing -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) actor
    leftOnlyPresent actor fiber found absent =
      case acceptedLeftEndpointCurrent name key world error value nameEq keyEq leftTrace rightTrace (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
        (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
          (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital))) actor fiber found of
        (generation ** current) =>
          case leftCurrentGenerationMapped (endpointRenaming sameInputs) actor generation current of
            Left vestigial => MkEndpointFiberRelatedModuloVestigial (Right (Left (vestigial, absent)))
            Right (other ** (_, otherCurrent)) =>
              case acceptedRightCurrentFiber name key world error value nameEq keyEq leftTrace rightTrace (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
                (replayAligned (chainReplayCapital (capitalPremises rightCapital))) (renameForward (expectedBridgeBijection sameInputs) actor) other otherCurrent of
                (_ ** otherFound) => absurd (nothingIsNotJust (trans (sym absent) otherFound))

    0 rightOnlyPresent : (actor : name) -> (fiber : Fiber name key value world error) ->
      lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal) = Nothing ->
        lookupFiber {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry rightFinal) = Just fiber -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) actor
    rightOnlyPresent actor fiber absent found =
      case acceptedRightEndpointCurrent name key world error value nameEq keyEq leftTrace rightTrace (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
        (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
          (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital))) (renameForward (expectedBridgeBijection sameInputs) actor) fiber found of
        (generation ** current) =>
          case rightCurrentGenerationMapped (endpointRenaming sameInputs) (renameForward (expectedBridgeBijection sameInputs) actor) generation current of
            Left vestigial => MkEndpointFiberRelatedModuloVestigial (Right (Right (Left (absent, vestigial))))
            Right (other ** (_, otherCurrent)) =>
              case acceptedLeftCurrentFiber name key world error value nameEq keyEq leftTrace rightTrace (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
                (replayAligned (chainReplayCapital (capitalPremises leftCapital))) (renameBackward (expectedBridgeBijection sameInputs) (renameForward (expectedBridgeBijection sameInputs) actor)) other otherCurrent of
                (otherFiber ** otherFound) => absurd (nothingIsNotJust (trans (sym absent)
                  (replace {p = \at => lookupFiber {name} {key} {world} {error} {value} @{nameEq} at
                    (registry leftFinal) = Just otherFiber}
                    (renameLeftInverse (expectedBridgeBijection sameInputs) actor) otherFound)))

    0 bothPresent : (actor : name) ->
      Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))) ->
      Elem (renameForward (expectedBridgeBijection sameInputs) actor)
        (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital))) ->
      (lf, rf : Fiber name key value world error) -> (foundL : lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal) = Just lf) -> (foundR : lookupFiber {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry rightFinal) = Just rf) ->
      retired lf = True -> retired rf = True ->
      installed (fiberLifecycle lf) = False -> installed (fiberLifecycle rf) = False ->
      bindings (ownedValues (fiberTable lf)) = [] -> bindings (ownedValues (fiberTable rf)) = [] ->
      EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) actor
    bothPresent actor inL inR lf rf foundL foundR retiredL retiredR inactiveL inactiveR emptyL emptyR =
      case endpointNameHasWithdrawnGeneration (canonicalEndpoint (canonicalSchedule leftCapital)) actor inL of
        (ordinalL ** memberL) =>
          case endpointNameHasWithdrawnGeneration (canonicalEndpoint (canonicalSchedule rightCapital)) (renameForward (expectedBridgeBijection sameInputs) actor) inR of
            (ordinalR ** memberR) =>
              classify ordinalL ordinalR memberL memberR
                (hasChild {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal))
                  (hasChild {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry rightFinal))
                Refl Refl
      where
        0 cleanL : fiberLifecycle lf = Inactive Nothing
        cleanL = l3r1WithdrawnFiberCleanInactive nameEq leftFinal (replayNoFailure (chainReplayCapital (capitalPremises leftCapital)))
          actor lf foundL inactiveL

        0 cleanR : fiberLifecycle rf = Inactive Nothing
        cleanR = l3r1WithdrawnFiberCleanInactive nameEq rightFinal (replayNoFailure (chainReplayCapital (capitalPremises rightCapital)))
          (renameForward (expectedBridgeBijection sameInputs) actor) rf foundR inactiveR

        0 finish : (ordinalL, ordinalR : Nat) ->
          (memberL : Elem (MkRegistrationGeneration actor ordinalL)
            (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
          (memberR : Elem (MkRegistrationGeneration
            (renameForward (expectedBridgeBijection sameInputs) actor) ordinalR) (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule rightCapital)))) ->
          Either (hasChild {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal) = False,
            hasChild {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry rightFinal) = False)
            (Either (hasChild {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal) = True)
              (hasChild {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry rightFinal) = True)) ->
          EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
            (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) actor
        finish ordinalL ordinalR memberL memberR children =
          case ( leftDeletedClosingClassification scanner (MkRegistrationGeneration actor ordinalL) memberL
               , rightDeletedClosingClassification scanner
                   (MkRegistrationGeneration (renameForward (expectedBridgeBijection sameInputs) actor) ordinalR) memberR
               ) of
            (MkDeletedGenerationClassification parentL componentL birthL stampL _,
             MkDeletedGenerationClassification parentR componentR birthR stampR _) =>
              case ( acceptedLeftEndpointCurrent name key world error value nameEq keyEq
                       leftTrace rightTrace (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
                       (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
                       (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital))) actor lf foundL
                   , acceptedRightEndpointCurrent name key world error value nameEq keyEq
                       leftTrace rightTrace (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
                       (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
                       (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital)))
                       (renameForward (expectedBridgeBijection sameInputs) actor) rf foundR
                   ) of
                ((currentL ** readL), (currentR ** readR)) =>
                  case ( closingRegistrationReadback nameEq keyEq leftTrace
                           (replayAligned (chainReplayCapital (capitalPremises leftCapital)))
                           (replayInitialEmpty (chainReplayCapital (capitalPremises leftCapital)))
                           leftUnique actor parentL componentL birthL
                           (acceptedLeftCurrentBirth name key world error value nameEq leftTrace rightTrace
                             (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
                             actor currentL readL) lf foundL
                       , closingRegistrationReadback nameEq keyEq rightTrace
                           (replayAligned (chainReplayCapital (capitalPremises rightCapital)))
                           (replayInitialEmpty (chainReplayCapital (capitalPremises rightCapital)))
                           rightUnique (renameForward (expectedBridgeBijection sameInputs) actor) parentR componentR birthR
                           (acceptedRightCurrentBirth name key world error value nameEq leftTrace rightTrace
                             (generatedGenerationBijection sameInputs) (generatedRegistrationTree sameInputs)
                             (renameForward (expectedBridgeBijection sameInputs) actor) currentR readR) rf foundR
                       ) of
                    ((birthOfL, metadataL), (birthOfR, metadataR)) => case children of
                      Left (noChildL, noChildR) =>
                        MkEndpointFiberRelatedModuloVestigial (Right (Right (Right
                          ( MkVestigialEndpointGeneration (MkRegistrationGeneration actor ordinalL)
                              (trans readL (cong Just (trans birthOfL stampL)))
                              (leftWithdrawnInAcceptedScanner scanner (MkRegistrationGeneration actor ordinalL) memberL)
                              lf foundL retiredL cleanL emptyL noChildL
                              (l3r1WithdrawnFiberUnsupported name key world error value nameEq keyEq
                                leftFinal actor lf foundL retiredL)
                          , MkVestigialEndpointGeneration
                              (MkRegistrationGeneration (renameForward (expectedBridgeBijection sameInputs) actor) ordinalR)
                              (trans readR (cong Just (trans birthOfR stampR)))
                              (rightWithdrawnInAcceptedScanner scanner
                                (MkRegistrationGeneration (renameForward (expectedBridgeBijection sameInputs) actor) ordinalR) memberR)
                              rf foundR retiredR cleanR emptyR noChildR
                              (l3r1WithdrawnFiberUnsupported name key world error value nameEq keyEq
                                rightFinal (renameForward (expectedBridgeBijection sameInputs) actor) rf foundR retiredR)
                          ))))
                      Right child => case closingAligned actor parentL parentR componentL componentR birthL birthR
                        (replace {p = \generation => Elem generation
                          (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule leftCapital)))} (sym stampL) memberL)
                        (replace {p = \generation => Elem generation
                          (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule rightCapital)))} (sym stampR) memberR)
                        lf rf foundL foundR child of
                          (parents, components) => MkEndpointFiberRelatedModuloVestigial (Left
                            (replace {p = \rows => MaybeFiberRelatedBy (expectedBridgeBijection sameInputs) (fst rows) (snd rows)}
                              (sym (cong2 (,) foundL foundR))
                              (RenamedPresent (l3r5CleanInactiveRelated (expectedBridgeBijection sameInputs) lf rf
                                (trans (sym (cong snd metadataL)) (trans components (cong snd metadataR)))
                                (replace {p = \pair => ParentRelatedBy (expectedBridgeBijection sameInputs) (fst pair) (snd pair)}
                                  (cong2 (,) (cong fst metadataL) (cong fst metadataR)) (ChildrenRelated parents))
                                (trans retiredL (sym retiredR)) cleanL cleanR))))

        0 classify : (ordinalL, ordinalR : Nat) ->
          Elem (MkRegistrationGeneration actor ordinalL)
            (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule leftCapital))) ->
          Elem (MkRegistrationGeneration
            (renameForward (expectedBridgeBijection sameInputs) actor) ordinalR) (endpointWithdrawnGenerations (canonicalEndpoint (canonicalSchedule rightCapital))) ->
          (childL, childR : Bool) ->
          hasChild {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal) = childL ->
          hasChild {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry rightFinal) = childR -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
            (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) actor
        classify l r inLeft inRight True _ childL _ = finish l r inLeft inRight (Right (Left childL))
        classify l r inLeft inRight False True _ childR = finish l r inLeft inRight (Right (Right childR))
        classify l r inLeft inRight False False childL childR = finish l r inLeft inRight (Left (childL, childR))

    0 choose : (actor : name) ->
      Dec (Elem actor (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital)))) ->
      Dec (Elem (renameForward (expectedBridgeBijection sameInputs) actor)
        (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))) -> EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree sameInputs) (expectedBridgeBijection sameInputs) actor
    choose actor (No outsideL) (No outsideR) = MkEndpointFiberRelatedModuloVestigial (Left
      (replayedCanonicalOuterControlOutsideSpike nameEq (expectedBridgeBijection sameInputs)
        (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule leftCapital))) (endpointWithdrawnNames (canonicalEndpoint (canonicalSchedule rightCapital)))
        (endpointControlsOutside (canonicalEndpoint (canonicalSchedule leftCapital))) (replayedControls replay)
        (replayBridgeControls bridge) (endpointControlsOutside (canonicalEndpoint (canonicalSchedule rightCapital))) actor outsideL outsideR))
    choose actor (Yes inL) (No outsideR) =
      case endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule leftCapital)) actor inL of
        NameAlreadyAbsent absentL canonicalAbsent => absentPair actor absentL (rightMissing canonicalAbsent)
        VestigialNameWithdrawn fiber found _ _ _ canonicalAbsent =>
          leftOnlyPresent actor fiber found (rightMissing canonicalAbsent)
      where
        0 rightMissing : lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor
          (registry (canonicalFinal (canonicalSchedule leftCapital))) =
          Nothing -> lookupFiber {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry rightFinal) = Nothing
        rightMissing absent = outerRightAbsentFromLeftCanonicalAbsentSpike (expectedBridgeBijection sameInputs) absent
          (controlPointwise (replayedControls replay) actor) (replayBridgeControls bridge actor)
          (endpointControlsOutside (canonicalEndpoint (canonicalSchedule rightCapital)) (renameForward (expectedBridgeBijection sameInputs) actor) outsideR)
    choose actor (No outsideL) (Yes inR) =
      case endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule rightCapital)) (renameForward (expectedBridgeBijection sameInputs) actor) inR of
        NameAlreadyAbsent absentR canonicalAbsent => absentPair actor (leftMissing canonicalAbsent) absentR
        VestigialNameWithdrawn fiber found _ _ _ canonicalAbsent =>
          rightOnlyPresent actor fiber (leftMissing canonicalAbsent) found
      where
        0 leftMissing : lookupFiber {name} {key} {world} {error} {value} @{nameEq} (renameForward (expectedBridgeBijection sameInputs) actor) (registry (canonicalFinal (canonicalSchedule rightCapital))) =
          Nothing -> lookupFiber {name} {key} {world} {error} {value} @{nameEq} actor (registry leftFinal) = Nothing
        leftMissing absent = outerLeftAbsentFromRightCanonicalAbsentSpike (expectedBridgeBijection sameInputs) absent
          (replayBridgeControls bridge actor) (controlPointwise (replayedControls replay) actor)
          (endpointControlsOutside (canonicalEndpoint (canonicalSchedule leftCapital)) actor outsideL)
    choose actor (Yes inL) (Yes inR) =
      case (endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule leftCapital)) actor inL, endpointNamesWithdrawn (canonicalEndpoint (canonicalSchedule rightCapital)) (renameForward (expectedBridgeBijection sameInputs) actor) inR) of
        (NameAlreadyAbsent absentL _, NameAlreadyAbsent absentR _) => absentPair actor absentL absentR
        (VestigialNameWithdrawn lf foundL _ _ _ _, NameAlreadyAbsent absentR _) => leftOnlyPresent actor lf foundL absentR
        (NameAlreadyAbsent absentL _, VestigialNameWithdrawn rf foundR _ _ _ _) => rightOnlyPresent actor rf absentL foundR
        (VestigialNameWithdrawn lf foundL retiredL inactiveL emptyL _,
         VestigialNameWithdrawn rf foundR retiredR inactiveR emptyR _) =>
           bothPresent actor inL inR lf rf foundL foundR retiredL retiredR inactiveL inactiveR emptyL emptyR
