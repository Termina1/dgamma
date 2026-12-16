module DGamma.CP5CanonicalReducedRoster

import DGamma.Calculus
import DGamma.Coeffects

import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignControlCore
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5L3R48ReadOriginalUndo
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23PhysicalClassification

import DGamma.CP5L3R39ClassifyExactBirth
import DGamma.CP5O20WholeClosingJoinSpike

import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R25RetainedNotDiscarded
import DGamma.CP5L3R26DiscardAtCheckedSplit
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Root command chronology survives the actual recursive Lemma 72 replay.
export
0 reducedRootProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {original : Transitions initial end} ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  rootProjection ne original = rootProjection ne (reducedTrace reduction)
reducedRootProjection reduction = matchedRootProjection (reductionSameExternalInputs reduction)

private
0 retainedAtNativeBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, end : SystemState name key value world error} -> {original : Transitions initial end} ->
  {event : RegistrationEvent name key world error value} -> L3R22RetainedCut ne original event ->
  (birth : LocatedGeneratedRegistration (eventChild event) (eventParent event) (eventComponent event) original **
    registrationGeneration birth = eventChildGeneration event)
retainedAtNativeBirth {event} (MkL3R22RetainedCut ordinal (MkRegistrationIndexState _ _ _ _) before afterState edge rest native shape indexed _) =
  case l3r22ReadLivePrefix native of
    (prior ** (split, count, _)) => (MkLocatedGeneratedRegistration before afterState prior edge rest shape split **
      trans (cong (MkRegistrationGeneration (eventChild event)) count) (sym (cong eventChildGeneration indexed)))

private
0 fromClassifiedList : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, end : SystemState name key value world error} -> {original : Transitions initial end} ->
  {stamp : RegistrationGeneration name} ->
  (history : List (gen : RegistrationGeneration name ** DeletedGenerationClassification name key world error value ne original gen)) ->
  Elem stamp (map classifiedGeneration history) -> DeletedGenerationClassification name key world error value ne original stamp
fromClassifiedList [] none = void (uninhabited none)
fromClassifiedList ((gen ** classified) :: _) Here = classified
fromClassifiedList (_ :: tail) (There later) = fromClassifiedList tail later

private
0 classificationInAcceptedScan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, end : SystemState name key value world error} -> {original : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex original index events ->
  (stamp : RegistrationGeneration name) -> DeletedGenerationClassification name key world error value ne original stamp ->
  Elem stamp (indexedDeletedGenerations index)
classificationInAcceptedScan {ne} {index} {events} scanned stamp
  (MkDeletedGenerationClassification parent component (MkLocatedGeneratedRegistration _ _ prior edge rest shape split) exact closes) =
  replace {p = \generation => Elem generation (indexedDeletedGenerations index)} exact
    (l3r26DiscardAtCheckedSplit prior edge rest (generationName stamp) parent component shape closes
      (replace {p = \word => O20NativeActivationScan ne 0 emptyRegistrationIndex word index events} (sym split) scanned))

||| Every input-retained generated birth has an exact physical counterpart
||| after Lemma 72, including generations already removed by either endpoint.
||| The accepted scan excludes the deleted classification at that same stamp;
||| cumulative accounting then supplies the actual remaining occurrence.
export
0 retainedInputSurvivesReduction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {original : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : O20NativeActivationScan ne 0 emptyRegistrationIndex original index events) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (birth : LocatedGeneratedRegistration (eventChild event) (eventParent event) (eventComponent event) (reducedTrace reduction) **
    registrationGeneration (canonicalToOriginal (cumulativeRegistrationAccounting reduction) birth) = eventChildGeneration event)
retainedInputSurvivesReduction {index} scan reduction event member =
  case retainedAtNativeBirth (l3r22LocateRetainedCut scan event member) of
    (originalBirth ** stamp) => case originalRegistrationAccounted (cumulativeRegistrationAccounting reduction) originalBirth of
      Left withdrawn => void (l3r25RetainedNotDiscarded scan event member
        (classificationInAcceptedScan scan (eventChildGeneration event)
          (fromClassifiedList (deletionGenerationHistory reduction)
            (replace {p = Elem (eventChildGeneration event)} (sym (deletionHistoryAligned reduction))
              (replace {p = \g => Elem g (endpointWithdrawnGenerations (cumulativeEndpoint reduction))} stamp withdrawn)))))
      Right (remaining ** same) => (remaining ** trans same stamp)

private
0 stampDictionary : {name : Type} -> DecEq name => DecEq (RegistrationGeneration name)
stampDictionary = %search

||| Follow any reached reduction birth backwards through the actual theory
||| of deletion. A closing-classified origin could never be its source:
||| a selected stamp is excluded at that very step, and an unselected
||| classification follows its genuine remaining closure to the next step.
export
0 reachedBirthOriginNotClosing : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end, finalState : SystemState name key value world error} ->
  (source : Transitions initial end) -> (target : Transitions initial finalState) ->
  CanonicalizationPremises name key world error value protocol ne ke source ->
  (derivation : ClosingFreeDeletionDerivation name key world error value protocol ne ke source target) ->
  NoClosingEpisodes name key world error value ne ke target ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component target) ->
  Not (DeletedGenerationClassification name key world error value ne source
    (registrationGeneration (replayGeneratedRegistrationOrigin (closingFreeDeletionOccurrenceFold derivation) birth)))
reachedBirthOriginNotClosing {name} {key} {world} {error} {value} ne ke protocol _ _ initialPremises (ClosingFreeDeletionDone source) noClosing birth classified =
  uninhabited (o20EveryDeletedGenerationSelected name key world error value protocol ne ke (stampDictionary @{ne})
    source source initialPremises (ClosingFreeDeletionDone source) noClosing (registrationGeneration birth) classified)
reachedBirthOriginNotClosing {name} {key} {world} {error} {value} ne ke protocol _ _ initialPremises
  (ClosingFreeDeletionStep source premises candidate node target rest) noClosing {child} {parent} {component} birth classified =
  follows classified
  where
    0 sourceStamp : LocatedGeneratedRegistration child parent component (survivingTrace (deletionResult node)) -> RegistrationGeneration name
    sourceStamp mid = registrationGeneration (replayGeneratedRegistrationOrigin (deletionOccurrenceCorrespondence node) mid)

    0 notSelected : (mid : LocatedGeneratedRegistration child parent component (survivingTrace (deletionResult node))) ->
      Not (Elem (sourceStamp mid) (selectedRegistrations candidate))
    notSelected mid member = case withdrawnRegistrationRemoved (deletionRegistrationAccounting node) (sourceStamp mid)
      (replace {p = Elem (sourceStamp mid)} (sym (deletionWithdrawnGenerationsExact node)) member) of
        (_ ** _ ** _ ** (_, forbid)) => forbid parent component mid (cong registrationGeneration (deletionRegistrationOriginExact node mid))

    0 mappedStamp : (mid : LocatedGeneratedRegistration child parent component (survivingTrace (deletionResult node))) ->
      generationForward (deletionProducerGenerationRenaming (deletionProducerCapital node)) (sourceStamp mid) = registrationGeneration mid
    mappedStamp mid = trans
      (cong (\c => generationForward (replayGenerationRenaming c) (sourceStamp mid)) (sym (deletionOccurrenceCorrespondenceExact node)))
      (replayGeneratedOrdinalPreserved (deletionOccurrenceCorrespondence node) mid)

    0 middleBirth : LocatedGeneratedRegistration child parent component (survivingTrace (deletionResult node))
    middleBirth = replayGeneratedRegistrationOrigin (closingFreeDeletionOccurrenceFold rest) birth

    0 follows : DeletedGenerationClassification name key world error value ne source (sourceStamp middleBirth) -> Void
    follows closing = case o20DeletionRetainedClosingBirth name key world error value protocol ne ke source premises candidate node
      (sourceStamp middleBirth) closing (notSelected middleBirth) of
        (existing ** (mapped, closes)) => reachedBirthOriginNotClosing ne ke protocol (survivingTrace (deletionResult node)) target
          (nextPremises node) rest noClosing birth
          (replace {p = DeletedGenerationClassification name key world error value ne (survivingTrace (deletionResult node))}
            (trans (sym mapped) (mappedStamp middleBirth))
            (MkDeletedGenerationClassification (deletedParent closing) (deletedComponent closing) existing Refl closes))

private
0 closingClassFromCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, end : SystemState name key value world error} -> {source : Transitions initial end} ->
  {child, parent : name} -> {component : Component key value world error} -> {site : Nat} ->
  L3R23ClosingCut ne source child parent component site ->
  DeletedGenerationClassification name key world error value ne source (MkRegistrationGeneration child site)
closingClassFromCut {child} {parent} {component} (MkL3R23ClosingCut (MkRegistrationIndexState _ _ _ _) before afterState edge rest native shape closes) =
  case l3r22ReadLivePrefix native of
    (prior ** (split, count, _)) => MkDeletedGenerationClassification parent component
      (MkLocatedGeneratedRegistration before afterState prior edge rest shape split)
      (cong (MkRegistrationGeneration child) count) (deletedParentEpisodeCloses closes)

||| Conversely every actual reduction birth decodes to a retained input row,
||| including a transient child gone from endpoint support. The exact
||| occurrence origin comes from the Lemma 72 derivation rather than a
||| separately supplied endpoint name map or a presumed accounting equality.
export
0 reducedBirthOriginInRetained : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (original : Transitions initial end) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : O20NativeActivationScan ne 0 emptyRegistrationIndex original index events) ->
  CanonicalizationPremises name key world error value protocol ne ke original ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component (reducedTrace reduction)) ->
  (event : RegistrationEvent name key world error value **
    (Elem event events, eventChild event = child, eventParent event = parent, eventComponent event = component,
     eventChildGeneration event = registrationGeneration (replayGeneratedRegistrationOrigin (reductionOccurrenceCorrespondence reduction) birth)))
reducedBirthOriginInRetained ne ke protocol original scan premises reduction birth =
  case l3r39ClassifyExactBirth scan (replayGeneratedRegistrationOrigin (reductionOccurrenceCorrespondence reduction) birth) of
    Left retained => retained
    Right closing => void (reachedBirthOriginNotClosing ne ke protocol original (reducedTrace reduction) premises
      (reductionDeletionDerivation reduction) (reducedClosingFree reduction) birth (closingClassFromCut closing))

||| The actual reduced Active row retains the original literal component;
||| endpoint effect equality is not substituted for this native lookup.
export
0 reductionActiveRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {original : Transitions initial end} ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (actor : name) -> (active : L3R65ActiveRow ne end actor) ->
  (target : L3R65ActiveRow ne (reducedFinal reduction) actor ** activeComponent target = activeComponent active)
reductionActiveRow {name} {key} {world} {error} {value} ne {end} reduction actor
  (MkL3R65ActiveRow component parent bit table undo view found) = read
    (foreignControlLookupFound ne actor (registry end) (registry (reducedFinal reduction))
      (MkFiber component parent bit table (Active undo view)) found
      (endpointControlsOutside (cumulativeEndpoint reduction) actor outside))
  where
    0 outside : Not (Elem actor (endpointWithdrawnNames (cumulativeEndpoint reduction)))
    outside member = contradict (endpointNamesWithdrawn (cumulativeEndpoint reduction) actor member)
      where
        0 contradict : WithdrawnNameResult ne actor end (reducedFinal reduction) -> Void
        contradict (NameAlreadyAbsent absent _) = nothingIsNotJust (trans (sym absent) found)
        contradict (VestigialNameWithdrawn fiber observed _ inactive _ _) =
          absurd (trans (sym (cong (\cell => installed (fiberLifecycle cell)) (justInjective (trans (sym observed) found)))) inactive)

    0 read : ForeignRelatedFiberFound name key world error value ne actor (registry end) (registry (reducedFinal reduction))
      (MkFiber component parent bit table (Active undo view)) ->
      (target : L3R65ActiveRow ne (reducedFinal reduction) actor ** activeComponent target = component)
    read (MkForeignRelatedFiberFound target at related) = readActive target at (targetActive related) (targetComponent related)
      where
        0 lifecycleActive : {deps : List key} -> {provision : CoeffectSpec key} ->
          {la, lb : Lifecycle key value world error name deps provision} ->
          LifecycleControlRelated la lb -> isActive la = True -> isActive lb = True
        lifecycleActive (ActiveControls _ _) _ = Refl
        lifecycleActive (InactiveControls _) Refl impossible
        lifecycleActive (ReloadingControls _ _ _) Refl impossible
        lifecycleActive (UnloadingControls _ _ _) Refl impossible

        0 targetActive : {peer : Fiber name key value world error} ->
          FiberControlRelated (MkFiber component parent bit table (Active undo view)) peer -> isActive (fiberLifecycle peer) = True
        targetActive (FibersControlRelated _ _ _ _ _ _ _ _ _ _ life) = lifecycleActive life Refl

        0 targetComponent : {peer : Fiber name key value world error} ->
          FiberControlRelated (MkFiber component parent bit table (Active undo view)) peer -> fiberComponent peer = component
        targetComponent (FibersControlRelated _ _ _ _ _ _ _ _ _ _ _) = Refl

        0 readActive : (target : Fiber name key value world error) ->
          lookupFiber @{ne} actor (registry (reducedFinal reduction)) = Just target ->
          isActive (fiberLifecycle target) = True -> fiberComponent target = component ->
          (row : L3R65ActiveRow ne (reducedFinal reduction) actor ** activeComponent row = component)
        readActive (MkFiber _ _ _ _ (Inactive _)) _ Refl _ impossible
        readActive (MkFiber _ _ _ _ (Reloading _ _ _)) _ Refl _ impossible
        readActive (MkFiber _ _ _ _ (Unloading _ _ _)) _ Refl _ impossible
        readActive (MkFiber other q retired live (Active next committed)) exact _ componentSame =
          (MkL3R65ActiveRow other q retired live next committed exact ** componentSame)

||| Every common activation slot has a physical reduced occurrence under
||| the exact same component program. This need not be a contiguous block.
export
0 reducedActivationSelection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {original : Transitions initial end} ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (actor : name) -> (active : L3R65ActiveRow ne end actor) ->
  NativeSubword (reducedTrace reduction) (activationWord actor (componentProgram (activeComponent active)))
reducedActivationSelection {name} {key} {world} {error} {value} ne ke reduction actor active =
  case reductionActiveRow ne reduction actor active of
    (target ** exact) => replace {p = \component => NativeSubword (reducedTrace reduction) (activationWord actor (componentProgram component))}
      exact (actualActivationSubword (l3r48ReadOriginalUndo ne ke actor (reducedTrace reduction)
        (replayAligned (chainReplayCapital (reducedPremises reduction))) (replayInitialEmpty (chainReplayCapital (reducedPremises reduction)))
        (activeComponent target) (activeParent target) (activeBit target) (activeTable target) (activeUndo target) (activeView target) (activeLookup target)))
