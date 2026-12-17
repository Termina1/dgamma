module DGamma.CP5CanonicalReducedControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryPlan
import DGamma.CP4DeletionGenerationStamped
import DGamma.CP5CanonicalControlSites
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameDeletion
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
emitKind : {name : Type} -> (eq : DecEq name) -> name -> name -> Bool -> List Bool
emitKind eq selected owner kind = case decEq @{eq} selected owner of
  Yes _ => [kind]
  No _ => []

private
ownedControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> Action name key value world error -> List Bool
ownedControl ne actor (ORetire other) = emitKind ne actor other False
ownedControl ne actor (ORemove other) = emitKind ne actor other True
ownedControl ne actor _ = []

public export
0 ownedControlWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> {first, end : SystemState name key value world error} -> Transitions first end -> List Bool
ownedControlWord ne actor NoTransitions = []
ownedControlWord ne actor (MoreTransitions step rest) =
  ownedControl ne actor (transitionAction step) ++ ownedControlWord ne actor rest

private
0 ownedControlAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {first, cut, end : SystemState name key value world error} ->
  (before : Transitions first cut) -> (after : Transitions cut end) ->
  ownedControlWord ne actor (appendTransitions before after) = ownedControlWord ne actor before ++ ownedControlWord ne actor after
ownedControlAppend ne actor NoTransitions after = Refl
ownedControlAppend ne actor (MoreTransitions step rest) after =
  trans (cong (ownedControl ne actor (transitionAction step) ++) (ownedControlAppend ne actor rest after))
    (appendAssociative (ownedControl ne actor (transitionAction step)) (ownedControlWord ne actor rest) (ownedControlWord ne actor after))

private
0 erasedIfForeign : {name : Type} -> (ne : DecEq name) -> (actor, other : name) -> (kind : Bool) ->
  Not (actor = other) -> emitKind ne actor other kind = []
erasedIfForeign ne actor other kind distinct with (decEq @{ne} actor other)
  erasedIfForeign ne actor other kind distinct | No _ = Refl
  erasedIfForeign ne actor other kind distinct | Yes same = void (distinct same)

private
0 nothingOwnedByGeneration : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (selected : List (RegistrationGeneration name)) ->
  (ordinal : Nat) -> (live : GenerationEnvironment name) -> GenerationEnvironmentStamped live ->
  ((g : RegistrationGeneration name) -> Elem g selected -> Not (generationName g = actor)) ->
  (action : Action name key value world error) -> GenerationOwnedActor ne selected ordinal live action ->
  ownedControl ne actor action = []
nothingOwnedByGeneration ne actor selected ordinal live stamped outside (ORetire other) (generation ** (read, member)) =
  erasedIfForeign ne actor other False (\same => outside generation member
    (trans (stamped other generation (currentGenerationEntryFromLookup ne other generation live read)) (sym same)))
nothingOwnedByGeneration ne actor selected ordinal live stamped outside (ORemove other) (generation ** (read, member)) =
  erasedIfForeign ne actor other True (\same => outside generation member
    (trans (stamped other generation (currentGenerationEntryFromLookup ne other generation live read)) (sym same)))
nothingOwnedByGeneration ne actor selected ordinal live stamped outside (OInsert _ _ _) _ = Refl
nothingOwnedByGeneration ne actor selected ordinal live stamped outside (LBegin _) _ = Refl
nothingOwnedByGeneration ne actor selected ordinal live stamped outside (LAdvance _) _ = Refl
nothingOwnedByGeneration ne actor selected ordinal live stamped outside (LDivert _) _ = Refl
nothingOwnedByGeneration ne actor selected ordinal live stamped outside (LLeave _) _ = Refl
nothingOwnedByGeneration ne actor selected ordinal live stamped outside (LUnload _) _ = Refl

private
0 lifecycleEmitsNoControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (action : Action name key value world error) ->
  isLifecycleAction action = True -> ownedControl ne actor action = []
lifecycleEmitsNoControl ne actor (OInsert _ _ _) Refl impossible
lifecycleEmitsNoControl ne actor (ORetire _) Refl impossible
lifecycleEmitsNoControl ne actor (ORemove _) Refl impossible
lifecycleEmitsNoControl ne actor (LBegin _) _ = Refl
lifecycleEmitsNoControl ne actor (LAdvance _) _ = Refl
lifecycleEmitsNoControl ne actor (LDivert _) _ = Refl
lifecycleEmitsNoControl ne actor (LLeave _) _ = Refl
lifecycleEmitsNoControl ne actor (LUnload _) _ = Refl

private
0 preservesControlProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) ->
  {drop : Nat -> GenerationEnvironment name -> Action name key value world error -> Type} ->
  {before, end, keptBefore, keptEnd : SystemState name key value world error} ->
  {source : Transitions before end} -> {target : Transitions keptBefore keptEnd} ->
  {ordinal : Nat} -> {live : GenerationEnvironment name} -> GenerationEnvironmentStamped live ->
  ((site : Nat) -> (scanned : GenerationEnvironment name) -> GenerationEnvironmentStamped scanned ->
    (action : Action name key value world error) -> drop site scanned action -> ownedControl ne actor action = []) ->
  GenerationActionSubsequence ne drop ordinal live source target -> ownedControlWord ne actor source = ownedControlWord ne actor target
preservesControlProjection ne actor stamped seal GenerationActionSubsequenceEnd = Refl
preservesControlProjection ne actor {ordinal} {live} stamped seal (KeepGenerationAction step _ reached _ _ exact later) =
  cong2 (++) (cong (ownedControl ne actor) exact) (preservesControlProjection ne actor
    (advanceGenerationEnvironmentPreservesStamped ne ordinal (transitionAction step) live stamped) seal later)
preservesControlProjection ne actor {ordinal} {live} stamped seal (DeleteGenerationAction step _ dropped later) =
  rewrite seal ordinal live stamped (transitionAction step) dropped in preservesControlProjection ne actor
    (advanceGenerationEnvironmentPreservesStamped ne ordinal (transitionAction step) live stamped) seal later

private
0 thatBirthStamp : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> UniqueRawNameInsertions name key world error value ne ke trace ->
  {x, y, px, py : name} -> {cx, cy : Component key value world error} ->
  (left : LocatedGeneratedRegistration x px cx trace) -> (right : LocatedGeneratedRegistration y py cy trace) ->
  x = y -> registrationGeneration left = registrationGeneration right
thatBirthStamp unique {x} {px} {py} {cx} {cy} left right Refl = cong (MkRegistrationGeneration x)
  (uniqueInsertionPosition unique x (ChildOf px) (ChildOf py) cx cy
    (generatedRegistrationActionOccurrence left) (generatedRegistrationActionOccurrence right))

private
0 remainingBirthExcludesSelectedName : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, end : SystemState name key value world error} -> {source : Transitions first end} ->
  {premises : CanonicalizationPremises name key world error value protocol ne ke source} ->
  {candidate : DeletableClosingEpisode name key world error value ne ke source} ->
  (step : DeletionChainStep name key world error value protocol ne ke source premises candidate) ->
  UniqueRawNameInsertions name key world error value ne ke source ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (kept : LocatedGeneratedRegistration actor parent component (survivingTrace (deletionResult step))) ->
  (gen : RegistrationGeneration name) -> Elem gen (selectedRegistrations candidate) -> Not (generationName gen = actor)
remainingBirthExcludesSelectedName {name} {key} {world} {error} {value} {ne} {source} {candidate}
    step unique {actor} {parent} {component} kept gen selected same =
  case withdrawnRegistrationRemoved (deletionRegistrationAccounting step) (registrationGeneration origin) withdrawn of
    (_ ** _ ** _ ** (_, forbid)) => forbid parent component kept
      (cong registrationGeneration (deletionRegistrationOriginExact step kept))
  where
    0 origin : LocatedGeneratedRegistration actor parent component source
    origin = replayGeneratedRegistrationOrigin (deletionOccurrenceCorrespondence step) kept

    0 classified : DeletedGenerationClassification name key world error value ne source gen
    classified = deletionGenerationClassified step gen selected

    0 withdrawn : Elem (registrationGeneration origin) (endpointWithdrawnGenerations (deletionEndpoint step))
    withdrawn = replace {p = \stamp => Elem stamp (endpointWithdrawnGenerations (deletionEndpoint step))}
      (trans (sym (deletedOccurrenceGeneration classified)) (thatBirthStamp unique (deletedOccurrence classified) origin same))
      (replace {p = Elem gen} (sym (deletionWithdrawnGenerationsExact step)) selected)

private
0 deletionStepControlProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, end : SystemState name key value world error} -> {source : Transitions first end} ->
  {premises : CanonicalizationPremises name key world error value protocol ne ke source} ->
  {candidate : DeletableClosingEpisode name key world error value ne ke source} ->
  (step : DeletionChainStep name key world error value protocol ne ke source premises candidate) ->
  UniqueRawNameInsertions name key world error value ne ke source ->
  (actor : name) -> {parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration actor parent component (survivingTrace (deletionResult step)) ->
  ownedControlWord ne actor source = ownedControlWord ne actor (survivingTrace (deletionResult step))
deletionStepControlProjection {name} {key} {world} {error} {value} ne {ke} {source} {candidate} step unique actor kept =
  trans (sym (cong (ownedControlWord ne actor) (locatedDecomposition located)))
    (trans (ownedControlAppend ne actor (traceBeforeOpening located)
      (appendTransitions (MoreTransitions (beginTransition (closedOpening (locatedEpisode located))) (closedTransitions (locatedEpisode located))) (traceAfterClosing located)))
      (trans (cong2 (++) beforeSame (trans (ownedControlAppend ne actor
        (MoreTransitions (beginTransition (closedOpening (locatedEpisode located))) (closedTransitions (locatedEpisode located)))
        (traceAfterClosing located)) (cong2 (++) middleSame suffixSame)))
        (sym (trans (ownedControlAppend ne actor (survivingBefore result) (appendTransitions (survivingEpisode result) (survivingAfter result)))
          (cong (ownedControlWord ne actor (survivingBefore result) ++)
            (ownedControlAppend ne actor (survivingEpisode result) (survivingAfter result)))))))
  where
    0 located : LocatedClosedEpisode name key world error value ne ke (selectedActor candidate) source
    located = selectedEpisode candidate

    0 result : DeletionResult name key world error value ne ke source (selectedActor candidate) located
      (selectedRegistrations candidate) (selectedStartOrdinal candidate) (selectedStartLive candidate)
    result = deletionResult step

    0 outside : (g : RegistrationGeneration name) -> Elem g (selectedRegistrations candidate) -> Not (generationName g = actor)
    outside = remainingBirthExcludesSelectedName step unique kept

    0 ordinary : (site : Nat) -> (scanned : GenerationEnvironment name) -> GenerationEnvironmentStamped scanned ->
      (action : Action name key value world error) -> GenerationOwnedActor ne (selectedRegistrations candidate) site scanned action ->
      ownedControl ne actor action = []
    ordinary site scanned stamp = nothingOwnedByGeneration ne actor (selectedRegistrations candidate) site scanned stamp outside

    0 closing : (site : Nat) -> (scanned : GenerationEnvironment name) -> GenerationEnvironmentStamped scanned ->
      (action : Action name key value world error) -> EpisodeGenerationDeletedActor ne (selectedActor candidate) (selectedRegistrations candidate) site scanned action ->
      ownedControl ne actor action = []
    closing site scanned stamp action (DeleteEpisodeGenerationLifecycle _ life) = lifecycleEmitsNoControl ne actor action life
    closing site scanned stamp action (DeleteRegisteredGeneration owned) = ordinary site scanned stamp action owned

    0 beforeSame : ownedControlWord ne actor (traceBeforeOpening located) = ownedControlWord ne actor (survivingBefore result)
    beforeSame = preservesControlProjection ne actor emptyGenerationEnvironmentStamped ordinary (beforeDeletion result)

    0 stampedOpen : GenerationEnvironmentStamped (selectedStartLive candidate)
    stampedOpen = generationTraceScanPreservesStamped ne (beforeGenerationScan result) emptyGenerationEnvironmentStamped

    0 middleSame : ownedControlWord ne actor (MoreTransitions (beginTransition (closedOpening (locatedEpisode located))) (closedTransitions (locatedEpisode located))) =
      ownedControlWord ne actor (survivingEpisode result)
    middleSame = preservesControlProjection ne actor stampedOpen closing (episodeDeletion result)

    0 suffixSame : ownedControlWord ne actor (traceAfterClosing located) = ownedControlWord ne actor (survivingAfter result)
    suffixSame = preservesControlProjection ne actor (generationTraceScanPreservesStamped ne (episodeGenerationScan result) stampedOpen)
      ordinary (afterDeletion result)

private
0 retainControlsAlongDeletion : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, end, reached : SystemState name key value world error} ->
  {source : Transitions first end} -> {target : Transitions first reached} ->
  (derivation : ClosingFreeDeletionDerivation name key world error value protocol ne ke source target) ->
  UniqueRawNameInsertions name key world error value ne ke source ->
  (actor : name) -> {parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration actor parent component target -> ownedControlWord ne actor source = ownedControlWord ne actor target
retainControlsAlongDeletion ne ke protocol (ClosingFreeDeletionDone tape) unique actor birth = Refl
retainControlsAlongDeletion {name} {key} {world} {error} {value} ne ke protocol (ClosingFreeDeletionStep source premises candidate step target rest) unique actor birth =
  trans (deletionStepControlProjection ne step unique actor
    (replayGeneratedRegistrationOrigin (closingFreeDeletionOccurrenceFold rest) birth))
    (retainControlsAlongDeletion ne ke protocol rest
      (uniqueInsertionsAfterDeletionDerivation name key world error value ne ke protocol
        (ClosingFreeDeletionStep source premises candidate step (survivingTrace (deletionResult step))
          (ClosingFreeDeletionDone (survivingTrace (deletionResult step)))) unique)
      actor birth)

||| All retire/remove commands for a retained generated birth survive the
||| actual reduction in their own physical order, including repeated Retire
||| and controls for a generation not resident at the final cut.
export
0 retainedControlsSurviveReduction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, end : SystemState name key value world error} -> {source : Transitions first end} ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  UniqueRawNameInsertions name key world error value ne ke source ->
  (actor : name) -> {parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration actor parent component (reducedTrace reduction) ->
  ownedControlWord ne actor source = ownedControlWord ne actor (reducedTrace reduction)
retainedControlsSurviveReduction ne ke protocol reduction unique actor birth =
  retainControlsAlongDeletion ne ke protocol (reductionDeletionDerivation reduction) unique actor birth

private
bump : Bool -> Nat -> Nat
bump True count = S count
bump False count = count

public export
0 kindMultiplicity : Bool -> List Bool -> Nat
kindMultiplicity kind [] = Z
kindMultiplicity kind (current :: rest) = bump (current == kind) (kindMultiplicity kind rest)

private
0 physicalHeadMultiplicity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (kind : Bool) -> (actor : name) -> (action : Action name key value world error) -> (tail : List Bool) ->
  bump (matchesControl ne kind actor action) (kindMultiplicity kind tail) = kindMultiplicity kind (ownedControl ne actor action ++ tail)
physicalHeadMultiplicity ne False actor (ORetire other) tail with (decEq @{ne} actor other)
  physicalHeadMultiplicity ne False actor (ORetire other) tail | Yes _ = Refl
  physicalHeadMultiplicity ne False actor (ORetire other) tail | No _ = Refl
physicalHeadMultiplicity ne False actor (ORemove other) tail with (decEq @{ne} actor other)
  physicalHeadMultiplicity ne False actor (ORemove other) tail | Yes _ = Refl
  physicalHeadMultiplicity ne False actor (ORemove other) tail | No _ = Refl
physicalHeadMultiplicity ne True actor (ORetire other) tail with (decEq @{ne} actor other)
  physicalHeadMultiplicity ne True actor (ORetire other) tail | Yes _ = Refl
  physicalHeadMultiplicity ne True actor (ORetire other) tail | No _ = Refl
physicalHeadMultiplicity ne True actor (ORemove other) tail with (decEq @{ne} actor other)
  physicalHeadMultiplicity ne True actor (ORemove other) tail | Yes _ = Refl
  physicalHeadMultiplicity ne True actor (ORemove other) tail | No _ = Refl
physicalHeadMultiplicity ne kind actor (OInsert _ _ _) tail = Refl
physicalHeadMultiplicity ne kind actor (LBegin _) tail = Refl
physicalHeadMultiplicity ne kind actor (LAdvance _) tail = Refl
physicalHeadMultiplicity ne kind actor (LDivert _) tail = Refl
physicalHeadMultiplicity ne kind actor (LLeave _) tail = Refl
physicalHeadMultiplicity ne kind actor (LUnload _) tail = Refl

export
0 nativeControlMultiplicity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (kind : Bool) -> (actor : name) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> length (nativeControlPositions ne kind actor trace) = kindMultiplicity kind (ownedControlWord ne actor trace)
nativeControlMultiplicity ne kind actor NoTransitions = Refl
nativeControlMultiplicity ne kind actor (MoreTransitions step rest) =
  inspect (matchesControl ne kind actor (transitionAction step)) Refl
  where
    0 inspect : (seen : Bool) -> matchesControl ne kind actor (transitionAction step) = seen ->
      length (nativeControlPositions ne kind actor (MoreTransitions step rest)) =
      kindMultiplicity kind (ownedControlWord ne actor (MoreTransitions step rest))
    inspect True exact = rewrite exact in trans (cong S (lengthMap {f = S} (nativeControlPositions ne kind actor rest)))
      (trans (cong S (nativeControlMultiplicity ne kind actor rest))
        (trans (cong (\kept => bump kept (kindMultiplicity kind (ownedControlWord ne actor rest))) (sym exact))
          (physicalHeadMultiplicity ne kind actor (transitionAction step) (ownedControlWord ne actor rest))))
    inspect False exact = rewrite exact in trans (lengthMap {f = S} (nativeControlPositions ne kind actor rest))
      (trans (nativeControlMultiplicity ne kind actor rest)
        (trans (cong (\kept => bump kept (kindMultiplicity kind (ownedControlWord ne actor rest))) (sym exact))
          (physicalHeadMultiplicity ne kind actor (transitionAction step) (ownedControlWord ne actor rest))))
