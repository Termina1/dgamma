module DGamma.CP5ReachedProjectionSource

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5O20WholeClosingJoinSpike
import DGamma.CP5ReachedAmbient
import DGamma.CP5ReachedEmptyRows
import DGamma.CP5ReachedEndpointEffects
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProjectionPlan
import DGamma.CP5ReachedProjectionRows
import DGamma.CP5ReachedProjectionRules
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5ReachedPruneInputs
import DGamma.CP5ReachedPruning
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 installedAtFinish :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {parent : name} ->
  {before, final : SystemState name key value world error} -> {tail : Transitions before final} ->
  InstalledTrace name key world error value ne ke parent tail -> installedAt @{ne} parent final = True
installedAtFinish (InstalledEnd live) = live
installedAtFinish (InstalledStep _ _ _ _ _ later) = installedAtFinish later

0 quietInstalledActive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (state : SystemState name key value world error) -> (actor : name) ->
  quiet @{ne} @{ke} state = True -> installedAt @{ne} actor state = True -> supportedActiveAt @{ne} actor state = True
quietInstalledActive ne ke state actor quietEnd installed = case decEq (supportedActiveAt @{ne} actor state) True of
  Yes active => active
  No notActive => inspect (supportedActiveAt @{ne} actor state) Refl notActive
  where
    0 inspect : (flag : Bool) -> supportedActiveAt @{ne} actor state = flag -> Not (flag = True) -> supportedActiveAt @{ne} actor state = True
    inspect True yes _ = yes
    inspect False no _ = void (uninhabited (trans (sym (quietInactive ne ke state quietEnd actor no)) installed))

0 namesInclude : {name : Type} -> {stamp : RegistrationGeneration name} -> {stamps : List (RegistrationGeneration name)} ->
  Elem stamp stamps -> Elem (generationName stamp) (map generationName stamps)
namesInclude Here = Here
namesInclude (There later) = There (namesInclude later)

0 ordinaryBirthScope :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (withdrawn : List name) ->
  {before, final : SystemState name key value world error} -> (tail : Transitions before final) ->
  (action : Action name key value world error) -> isGeneratedRegistrationAction action = False ->
  ReachedBirthScope ne ke withdrawn tail action
ordinaryBirthScope _ _ _ _ (OInsert _ Root _) _ = ()
ordinaryBirthScope _ _ _ _ (OInsert _ (ChildOf _) _) Refl impossible
ordinaryBirthScope _ _ _ _ (ORetire _) _ = ()
ordinaryBirthScope _ _ _ _ (ORemove _) _ = ()
ordinaryBirthScope _ _ _ _ (LBegin _) _ = ()
ordinaryBirthScope _ _ _ _ (LAdvance _) _ = ()
ordinaryBirthScope _ _ _ _ (LDivert _) _ = ()
ordinaryBirthScope _ _ _ _ (LLeave _) _ = ()
ordinaryBirthScope _ _ _ _ (LUnload _) _ = ()

||| Build all scan facts from the same real source tape and authenticated
||| birth classification used by reached Lemma-57 pruning. A retained birth
||| supplies its parent's continuous installation by the scanner's literal
||| no-Unload proof and its own licensed Reloading cursor.
export
0 reachedProjectionFacts :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  ReachedTapeData ne ke protocol original ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan ne original index events -> ReachedProjectionFacts ne ke (closingNames index) original
reachedProjectionFacts {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {final} {original} originalData {index} scan =
  walk NoTransitions Refl (reachedBirthScan scan)
  where
    0 seedsAt : {before : SystemState name key value world error} -> (prior : Transitions initial before) ->
      (suffix : Transitions before final) -> appendTransitions prior suffix = original -> EmptyIdleSeeds ne before
    seedsAt prior suffix split actor cell found stopped = trans
      (sym (cong bindings (projectedActorTable ne actor before cell found)))
      (reachedInactiveEntriesFromEmpty ne ke actor prior (reachedEmpty0 originalData)
        (fst (alignedAppendSplit prior suffix
          (replace {p = AlignedTransitions name key world error value ne ke} (sym split) (reachedAligned originalData))))
        (noAmbientWritesUnderEmbedding (\hop, there => replace {p = OccursIn hop} split
          (appendLeftOccurrenceEmbedding prior suffix hop there)) (reachedSilent originalData)) stopped)

    0 finishStep : {before, middle : SystemState name key value world error} -> (prior : Transitions initial before) ->
      (step : Transition before middle) -> (rest : Transitions middle final) ->
      (split : appendTransitions prior (MoreTransitions step rest) = original) ->
      ReachedBirthScope ne ke (closingNames index) (MoreTransitions step rest) (transitionAction step) ->
      ReachedProjectionFacts ne ke (closingNames index) rest ->
      ReachedProjectionFacts ne ke (closingNames index) (MoreTransitions step rest)
    finishStep prior step rest split scope later = ProjectionFactsStep
      (reachedEdgeAmbient step (replace {p = OccursIn step} split
        (appendRightOccurrenceEmbedding prior step OccursHere)) (reachedSilent originalData))
      (seedsAt prior (MoreTransitions step rest) split) scope later

    0 rejectedBirth : {before, middle : SystemState name key value world error} ->
      (prior : Transitions initial before) -> (step : Transition before middle) -> (rest : Transitions middle final) ->
      (split : appendTransitions prior (MoreTransitions step rest) = original) ->
      (child, parent : name) -> (component : Component key value world error) ->
      transitionAction step = OInsert child (ChildOf parent) component -> ActionOccurs (LUnload parent) rest ->
      Elem child (closingNames index)
    rejectedBirth prior step rest split child parent component shape unload =
      certify (MkLocatedGeneratedRegistration before middle prior step rest shape split) unload
      where
        0 certify : (birth : LocatedGeneratedRegistration child parent component original) ->
          ActionOccurs (LUnload parent) (afterRegistration birth) -> Elem child (closingNames index)
        certify birth closes = namesInclude {stamp = registrationGeneration birth} (classInScanner scan (registrationGeneration birth)
          (MkDeletedGenerationClassification parent component birth Refl closes))

    0 parentKeeps : {before, middle : SystemState name key value world error} ->
      (prior : Transitions initial before) -> (step : Transition before middle) -> (rest : Transitions middle final) ->
      (split : appendTransitions prior (MoreTransitions step rest) = original) ->
      (child, parent : name) -> (component : Component key value world error) ->
      transitionAction step = OInsert child (ChildOf parent) component -> NoParentUnload parent rest ->
      FinalEpisodeAt ne ke parent (MoreTransitions step rest)
    parentKeeps prior step rest split child parent component shape noUnload =
      let 0 installed = o19InstalledNoUnloadTrace ne ke parent (MoreTransitions step rest)
            (snd (alignedAppendSplit prior (MoreTransitions step rest)
              (replace {p = AlignedTransitions name key world error value ne ke} (sym split) (reachedAligned originalData))))
            (NoParentUnloadStep step rest (\same => rejects shape same) noUnload)
            (o20ParentInstalledAtRegistrationCut name key world error value protocol ne prior step rest child parent component shape
              (replace {p = RegistrationDiscipline protocol ne} (sym split) (reachedDiscipline originalData))) in
      MkFinalEpisodeAt installed (quietInstalledActive ne ke final parent (reachedQuiet originalData) (installedAtFinish installed))
      where
        0 rejects : {act : Action name key value world error} -> act = OInsert child (ChildOf parent) component -> Not (act = LUnload parent)
        rejects Refl Refl impossible

    0 walk : {before : SystemState name key value world error} ->
      (prior : Transitions initial before) -> {suffix : Transitions before final} -> appendTransitions prior suffix = original ->
      {site : Nat} -> {atCut : RegistrationIndexState name} -> {rows : List (RegistrationEvent name key world error value)} ->
      O20NativeActivationScan ne site atCut suffix index rows -> ReachedProjectionFacts ne ke (closingNames index) suffix
    walk prior split O20ActivationScanEnd = ProjectionFactsEnd
    walk prior split (O20ActivationScanOrdinary action step rest shape ordinary later) = finishStep prior step rest split
      (replace {p = ReachedBirthScope ne ke (closingNames index) (MoreTransitions step rest)} (sym shape)
        (ordinaryBirthScope ne ke (closingNames index) (MoreTransitions step rest) action ordinary))
      (walk (appendTransitions prior (MoreTransitions step NoTransitions))
        (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) later)
    walk prior split {atCut = MkRegistrationIndexState _ _ _ _} (O20ActivationScanDeleted {child} {parent} {component} step rest shape deleted later) = finishStep prior step rest split
      (replace {p = ReachedBirthScope ne ke (closingNames index) (MoreTransitions step rest)} (sym shape)
        (\survives => void (survives (rejectedBirth prior step rest split child parent component shape (deletedParentEpisodeCloses deleted)))))
      (walk (appendTransitions prior (MoreTransitions step NoTransitions))
        (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) later)
    walk prior split {atCut = MkRegistrationIndexState _ _ _ _} (O20ActivationScanRetained {child} {parent} {component} step rest shape retained later) = finishStep prior step rest split
      (replace {p = ReachedBirthScope ne ke (closingNames index) (MoreTransitions step rest)} (sym shape)
        (\_ => parentKeeps prior step rest split child parent component shape (survivingParentEpisodeOpen retained)))
      (walk (appendTransitions prior (MoreTransitions step NoTransitions))
        (trans (appendTransitionsAssociative prior (MoreTransitions step NoTransitions) rest) split) later)

||| The authenticated closing-generation scope contains no retained Active
||| actor. This uses the native leaf-pruning proof for these very names.
export
0 reachedActiveOutsideWithdrawals :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  (physical : ReachedTapeData ne ke protocol original) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan ne original index events ->
  (actor : name) -> supportedActiveAt @{ne} actor final = True -> Not (Elem actor (closingNames index))
reachedActiveOutsideWithdrawals {name} {key} {world} {error} {value} {ne} {ke} {protocol} {final} {index} physical scan actor active omitted =
  case endpointNamesWithdrawn (reachedPruningEndpoint (silentPruneData physical) scan (reachedClosingPruning (silentPruneData physical) scan)) actor omitted of
    NameAlreadyAbsent missing _ => void (uninhabited (trans (sym (rewrite missing in Refl)) active))
    VestigialNameWithdrawn cell found _ inactive _ _ => reject cell found inactive
  where
    0 reject : (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry final) = Just cell ->
      installed (fiberLifecycle cell) = False -> Void
    reject (MkFiber _ _ _ _ (Active _ _)) _ Refl impossible
    reject (MkFiber _ _ _ _ (Reloading _ _ _)) _ Refl impossible
    reject (MkFiber _ _ _ _ (Unloading _ _ _)) _ Refl impossible
    reject (MkFiber _ _ _ _ (Inactive _)) found _ = uninhabited (trans (sym (rewrite found in Refl)) active)

||| Native closing-free tape from one original only. Inhabitation needs no
||| second accepted execution, no native independence and no assumed
||| success of the original labels at projected cuts.
export
0 projectReachedOriginal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  (physical : ReachedTapeData ne ke protocol original) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReachedPruneScan ne original index events -> ReachedProjectionTape ne ke protocol (closingNames index) Z original initial
projectReachedOriginal {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {final} {original} physical {index} scan =
  projectReachedTape ne ke protocol (closingNames index) Z initial (reachedAligned physical) (reachedDiscipline physical)
    (reachedTotal physical) (reachedProjectionFacts physical scan) (reachedValid0 physical) (reachedValid0 physical)
    (reachedQuiet physical) (reachedActiveOutsideWithdrawals physical scan) Refl startFrame
  where
    0 startFrame : CutProjection ne ke (closingNames index) original initial
    startFrame actor = read initial (reachedEmpty0 physical)
      where
        0 read : (state : SystemState name key value world error) -> bindings (registry state) = [] ->
          ProjectedRow {name} {key} {world} {error} {value} (closingNames index) actor (FinalEpisodeAt ne ke actor original)
            (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry state)) (lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry state))
        read (MkSystemState _ (MkCoeffectContext [] _)) Refl = NeverPresent
