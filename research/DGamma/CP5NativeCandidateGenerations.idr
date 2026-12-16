module DGamma.CP5NativeCandidateGenerations

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationUnique
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP4DeletionSelectedDeletedOrchestration
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R11ScanNativeGenerations
import DGamma.CP5L3R27SplitGenerationScan
import DGamma.CP5R216OriginalRelease
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.CP5L3R11PlainLiveAdvance
import DGamma.CP5L3R11GeneratedLiveAdvance
import DGamma.CP5O20GlobalActivationHistorySpike
import Decidable.Equality

%default total
%unbound_implicits off

private
0 generationStep :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {before, cut, end : SystemState name key value world error} -> {site, finalSite : Nat} ->
  {index : RegistrationIndexState name} -> {finalLive, nextLive : GenerationEnvironment name} ->
  (step : Transition before cut) -> (tail : Transitions cut end) ->
  nextLive = advanceGenerationEnvironment @{ne} site (transitionAction step) (indexedLiveGenerations index) ->
  GenerationTraceScan ne (S site) nextLive tail finalSite finalLive ->
  GenerationTraceScan ne site (indexedLiveGenerations index) (MoreTransitions step tail) finalSite finalLive
generationStep {ne} {site} {finalSite} {finalLive} step tail same later = GenerationTraceScanStep step tail
  (replace {p = \live => GenerationTraceScan ne (S site) live tail finalSite finalLive} same later)

||| The final live table of the authenticated registration scan is the
||| final live table of the actual generation-only execution, with physical
||| ordinals. Classifying a birth changes counters/history, not liveness.
export
0 candidateScanGenerations :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  {site : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne site index tape finalIndex events ->
  (finalSite : Nat ** GenerationTraceScan ne site (indexedLiveGenerations index) tape finalSite (indexedLiveGenerations finalIndex))
candidateScanGenerations {site} O20ActivationScanEnd = (site ** GenerationTraceScanEnd)
candidateScanGenerations {ne} {site} {index} (O20ActivationScanOrdinary action step tail shape _ later) =
  case candidateScanGenerations later of
    (endSite ** scan) => (endSite ** generationStep {index} step tail
      (trans (l3r11PlainLiveAdvance ne site action index)
        (cong (\a => advanceGenerationEnvironment @{ne} site a (indexedLiveGenerations index)) (sym shape))) scan)
candidateScanGenerations {ne} {site} {index} (O20ActivationScanDeleted {child} {parent} {component} step tail shape _ later) =
  case candidateScanGenerations later of
    (endSite ** scan) => (endSite ** generationStep {index} step tail
      (trans (fst (l3r11GeneratedLiveAdvance ne site child parent component index))
        (cong (\a => advanceGenerationEnvironment @{ne} site a (indexedLiveGenerations index)) (sym shape))) scan)
candidateScanGenerations {ne} {site} {index} (O20ActivationScanRetained {child} {parent} {component} step tail shape _ later) =
  case candidateScanGenerations later of
    (endSite ** scan) => (endSite ** generationStep {index} step tail
      (trans (snd (l3r11GeneratedLiveAdvance ne site child parent component index))
        (cong (\a => advanceGenerationEnvironment @{ne} site a (indexedLiveGenerations index)) (sym shape))) scan)

private
0 QueryChange :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (actor : name) -> Nat -> Action name key value world error -> GenerationEnvironment name -> Type
QueryChange {name} {key} {world} {error} {value} ne actor site act live =
  Either (lookupCurrentGeneration @{ne} actor (advanceGenerationEnvironment @{ne} site act live) = lookupCurrentGeneration @{ne} actor live)
    (Either
      (parent : Parent name ** component : Component key value world error **
        (act = OInsert actor parent component, lookupCurrentGeneration @{ne} actor
          (advanceGenerationEnvironment @{ne} site act live) = Just (MkRegistrationGeneration actor site)))
      (act = ORemove actor, lookupCurrentGeneration @{ne} actor (advanceGenerationEnvironment @{ne} site act live) = Nothing))

private
0 queryTransition :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (actor : name) -> (site : Nat) -> (act : Action name key value world error) -> (live : GenerationEnvironment name) ->
  GenerationEnvironmentNamesUnique live -> QueryChange ne actor site act live
queryTransition ne actor site (OInsert newborn parent component) live _ = case decEq @{ne} actor newborn of
  Yes Refl => Right (Left (parent ** component ** (Refl, lookupPutCurrentSelf ne actor (MkRegistrationGeneration actor site) live)))
  No apart => Left (lookupAdvanceGenerationOther ne site (OInsert newborn parent component) actor apart live)
queryTransition {name} {key} {world} {error} {value} ne actor site (ORemove removed) live unique = case decEq @{ne} actor removed of
  Yes Refl => Right (Right (Refl, lookupDeleteCurrentSelf ne actor live unique))
  No apart => Left (lookupAdvanceGenerationOther ne site (the (Action name key value world error) (ORemove removed)) actor apart live)
queryTransition ne actor site (ORetire _) live _ = Left Refl
queryTransition ne actor site (LBegin _) live _ = Left Refl
queryTransition ne actor site (LAdvance _) live _ = Left Refl
queryTransition ne actor site (LDivert _) live _ = Left Refl
queryTransition ne actor site (LLeave _) live _ = Left Refl
queryTransition ne actor site (LUnload _) live _ = Left Refl

private
0 birthAfterAbsent :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  {site, finalSite : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  GenerationTraceScan ne site live tape finalSite finalLive -> GenerationEnvironmentNamesUnique live ->
  (actor : name) -> lookupCurrentGeneration @{ne} actor live = Nothing ->
  (stamp : RegistrationGeneration name) -> lookupCurrentGeneration @{ne} actor finalLive = Just stamp ->
  (parent : Parent name ** component : Component key value world error ** LocatedActionOccurrence (OInsert actor parent component) tape)
birthAfterAbsent GenerationTraceScanEnd _ _ none _ here = void (nothingIsNotJust (trans (sym none) here))
birthAfterAbsent {name} {key} {world} {error} {value} {ne} {site} {live}
    (GenerationTraceScanStep step tail scanned) unique actor none stamp found =
  case queryTransition ne actor site (transitionAction step) live unique of
    Left unchanged => later (trans unchanged none)
    Right (Right (_, absent)) => later absent
    Right (Left (parent ** component ** (shape, _))) =>
      (parent ** component ** MkLocatedActionOccurrence _ _ NoTransitions step tail shape Refl)
  where
    0 later : lookupCurrentGeneration @{ne} actor (advanceGenerationEnvironment @{ne} site (transitionAction step) live) = Nothing ->
      (parent : Parent name ** component : Component key value world error **
        LocatedActionOccurrence (OInsert actor parent component) (MoreTransitions step tail))
    later absent = case birthAfterAbsent scanned (advanceGenerationEnvironmentPreservesUnique ne site (transitionAction step) live unique)
        actor absent stamp found of
      (parent ** component ** occurrence) => (parent ** component ** currentBirthPrependLocation name key world error value
        step tail (OInsert actor parent component) occurrence)

private
0 removeOrPresent :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  {site, finalSite : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  GenerationTraceScan ne site live tape finalSite finalLive -> GenerationEnvironmentNamesUnique live ->
  (actor : name) -> (stamp : RegistrationGeneration name) -> lookupCurrentGeneration @{ne} actor live = Just stamp ->
  Either (LocatedActionOccurrence (ORemove actor) tape)
    (finalStamp : RegistrationGeneration name ** lookupCurrentGeneration @{ne} actor finalLive = Just finalStamp)
removeOrPresent GenerationTraceScanEnd _ _ stamp found = Right (stamp ** found)
removeOrPresent {name} {key} {world} {error} {value} {ne} {site} {live}
    (GenerationTraceScanStep step tail scanned) unique actor stamp found =
  case queryTransition ne actor site (transitionAction step) live unique of
    Left unchanged => later stamp (trans unchanged found)
    Right (Right (shape, _)) => Left (MkLocatedActionOccurrence _ _ NoTransitions step tail shape Refl)
    Right (Left (_ ** _ ** (_, next))) => later (MkRegistrationGeneration actor site) next
  where
    0 later : (there : RegistrationGeneration name) ->
      lookupCurrentGeneration @{ne} actor (advanceGenerationEnvironment @{ne} site (transitionAction step) live) = Just there ->
      Either (LocatedActionOccurrence (ORemove actor) (MoreTransitions step tail))
        (finalStamp : RegistrationGeneration name ** lookupCurrentGeneration @{ne} actor finalLive = Just finalStamp)
    later there present = case removeOrPresent scanned (advanceGenerationEnvironmentPreservesUnique ne site (transitionAction step) live unique)
        actor there present of
      Left occurrence => Left (currentBirthPrependLocation name key world error value step tail (ORemove actor) occurrence)
      Right current => Right current

||| A final current stamp cannot coexist with an actual removal of its raw
||| name. The removal guard authenticates an earlier birth; its final
||| presence would require a distinct later birth, violating raw freshness.
export
0 candidateCurrentExcludesRemoval :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  (tape : Transitions initial end) -> AlignedTransitions name key world error value ne ke tape ->
  bindings (registry initial) = [] -> UniqueRawNameInsertions name key world error value ne ke tape ->
  {finalSite : Nat} -> {finalLive : GenerationEnvironment name} -> GenerationTraceScan ne 0 [] tape finalSite finalLive ->
  (actor : name) -> (stamp : RegistrationGeneration name) -> lookupCurrentGeneration @{ne} actor finalLive = Just stamp ->
  Not (LocatedActionOccurrence (ORemove actor) tape)
candidateCurrentExcludesRemoval {name} {key} {world} {error} {value} ne ke tape aligned empty unique {finalSite} {finalLive}
    scan actor stamp found (MkLocatedActionOccurrence before afterState prior edge rest shape split) =
  case l3r27SplitGenerationScan prior (MoreTransitions edge rest)
      (replace {p = \run => GenerationTraceScan ne 0 [] run finalSite finalLive} (sym split) scan) of
    (site ** live ** (_, scannedPrior, GenerationTraceScanStep _ _ later)) =>
      case birthAfterAbsent later (advanceGenerationEnvironmentPreservesUnique ne site (transitionAction edge) live
          (generationTraceScanPreservesUnique ne scannedPrior UniqueNil)) actor
          (trans (cong (\a => lookupCurrentGeneration @{ne} actor (advanceGenerationEnvironment @{ne} site a live)) shape)
            (lookupDeleteCurrentSelf ne actor live (generationTraceScanPreservesUnique ne scannedPrior UniqueNil))) stamp found of
        (parent ** component ** reborn) => case locatedRemoveSource ne ke tape aligned actor
            (MkLocatedActionOccurrence before afterState prior edge rest shape split) of
          MkRemoveSourceView cell resident _ _ => denyRebirth cell resident parent component reborn
  where
    0 denyRebirth : (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry before) = Just cell ->
      (parent : Parent name) -> (component : Component key value world error) -> LocatedActionOccurrence (OInsert actor parent component) rest -> Void
    denyRebirth cell resident parent component reborn =
      uniqueBirthsAcrossCutImpossible name key world error value ne ke prior (MoreTransitions edge rest)
        (replace {p = UniqueRawNameInsertions name key world error value ne ke} (sym split) unique) actor
        (fiberParent cell) parent (fiberComponent cell) component
        (rawMetadataBirthAtPrefix name key world error value ne ke prior prior NoTransitions
          (currentBirthTraceAppendEmpty name key world error value prior)
          (alignedBeforePhysicalHit {trace = tape} (MkLocatedActionOccurrence before afterState prior edge rest shape split) aligned)
          empty actor cell resident)
        (currentBirthPrependLocation name key world error value edge rest (OInsert actor parent component) reborn)

||| A physical raw birth stays current at the precise stamped position
||| unless an actual removal of that actor occurs. No comparison of whole
||| trace words is used.
export
0 candidateCurrentOrRemoval :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  (tape : Transitions initial end) -> UniqueRawNameInsertions name key world error value ne ke tape ->
  {finalSite : Nat} -> {finalLive : GenerationEnvironment name} -> GenerationTraceScan ne 0 [] tape finalSite finalLive ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert actor parent component) tape) ->
  Either (LocatedActionOccurrence (ORemove actor) tape)
    (lookupCurrentGeneration @{ne} actor finalLive = Just (locatedRegistrationGeneration birth))
candidateCurrentOrRemoval {name} {key} {world} {error} {value} ne ke tape unique {finalSite} {finalLive}
    scan actor parent component (MkLocatedActionOccurrence before afterState prior edge rest shape split) =
  case l3r27SplitGenerationScan prior (MoreTransitions edge rest)
      (replace {p = \run => GenerationTraceScan ne 0 [] run finalSite finalLive} (sym split) scan) of
    (site ** live ** (_, scannedPrior, GenerationTraceScanStep _ _ later)) =>
      case removeOrPresent later (advanceGenerationEnvironmentPreservesUnique ne site (transitionAction edge) live
          (generationTraceScanPreservesUnique ne scannedPrior UniqueNil)) actor (MkRegistrationGeneration actor site)
          (trans (cong (\a => lookupCurrentGeneration @{ne} actor (advanceGenerationEnvironment @{ne} site a live)) shape)
            (lookupPutCurrentSelf ne actor (MkRegistrationGeneration actor site) live)) of
        Left removed => Left (replace {p = \run => LocatedActionOccurrence (ORemove actor) run} split
          (afterCutOccurrence name key world error value prior (MoreTransitions edge rest) (ORemove actor)
            (currentBirthPrependLocation name key world error value edge rest (ORemove actor) removed)))
        Right (stamp ** found) => Right (trans found (cong Just (correctStamp stamp found)))
  where
    0 correctStamp : (stamp : RegistrationGeneration name) -> lookupCurrentGeneration @{ne} actor finalLive = Just stamp ->
      stamp = MkRegistrationGeneration actor (transitionCount prior)
    correctStamp stamp found = case currentBirthFromGenerationScan name key world error value ne tape finalSite finalLive scan actor stamp found of
      current => trans (currentBirthStampExact current) (cong (MkRegistrationGeneration actor)
        (uniqueInsertionPosition unique actor (currentBirthParent current) parent (currentBirthComponent current) component
          (currentLocatedBirth current) (MkLocatedActionOccurrence before afterState prior edge rest shape split)))

||| Historical birth slots and physical removal slots, in a common raw
||| namespace. This telescope does not compare any endpoint lookup. A root
||| birth fixes its raw external name; a retained child may be renamed.
public export
record CandidateLifetimes {name, key, world, error : Type} {value : key -> Type}
  {initial, endL, endR : SystemState name key value world error}
  (left : Transitions initial endL) (right : Transitions initial endR)
  (rho : NameBijection name) (mapping : RegistrationGenerationBijection name) where
  constructor MkCandidateLifetimes
  0 candidateBirthForward : (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    (born : LocatedActionOccurrence (OInsert actor parent component) left) ->
    (role : Parent name ** peer : LocatedActionOccurrence (OInsert (renameForward rho actor) role component) right **
      generationForward mapping (locatedRegistrationGeneration born) = locatedRegistrationGeneration peer)
  0 candidateBirthBackward : (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    (born : LocatedActionOccurrence (OInsert actor parent component) right) ->
    (role : Parent name ** peer : LocatedActionOccurrence (OInsert (renameBackward rho actor) role component) left **
      generationBackward mapping (locatedRegistrationGeneration born) = locatedRegistrationGeneration peer)
  0 candidateRootFixedL : (actor : name) -> (component : Component key value world error) ->
    LocatedActionOccurrence (OInsert actor Root component) left -> renameForward rho actor = actor
  0 candidateRootFixedR : (actor : name) -> (component : Component key value world error) ->
    LocatedActionOccurrence (OInsert actor Root component) right -> renameBackward rho actor = actor
  0 candidateRemovalForward : (actor : name) -> LocatedActionOccurrence (ORemove actor) left ->
    LocatedActionOccurrence (ORemove (renameForward rho actor)) right
  0 candidateRemovalBackward : (actor : name) -> LocatedActionOccurrence (ORemove actor) right ->
    LocatedActionOccurrence (ORemove (renameBackward rho actor)) left

||| Current-generation matching follows from paired lifetime occurrences,
||| not from equal registries: an unpaired physical removal at the mapped
||| name would give a removal of a generation still current on the source.
export
0 candidateCurrentRenaming :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  AlignedTransitions name key world error value ne ke left -> AlignedTransitions name key world error value ne ke right ->
  bindings (registry initial) = [] ->
  UniqueRawNameInsertions name key world error value ne ke left -> UniqueRawNameInsertions name key world error value ne ke right ->
  (rho : NameBijection name) -> (mapping : RegistrationGenerationBijection name) ->
  (tree : RegistrationCorrespondenceByGeneration ne mapping left right) ->
  {siteL, siteR : Nat} ->
  GenerationTraceScan ne 0 [] left siteL (leftFinalGenerations tree) ->
  GenerationTraceScan ne 0 [] right siteR (rightFinalGenerations tree) ->
  CandidateLifetimes left right rho mapping ->
  (current : CurrentEndpointRenaming ne ke mapping left right tree ** currentNameBijection current = rho)
candidateCurrentRenaming {name} {key} {world} {error} {value} ne ke {endL} {endR} left right alignedL alignedR empty uniqueL uniqueR
    rho mapping tree {siteL} {siteR} scanL scanR mates =
  (MkCurrentEndpointRenaming {nameEq = ne} {keyEq = ke} {generationRenaming = mapping} {left} {right} {registrations = tree} rho
    fixedL fixedR (\actor, stamp, found => Right (forward actor stamp found))
    (\actor, stamp, found => Right (backward actor stamp found)) ** Refl)
  where
    0 fixedL : (actor : name) -> (cell : Fiber name key value world error) ->
      lookupFiber @{ne} actor (registry endL) = Just cell -> fiberParent cell = Root -> renameForward rho actor = actor
    fixedL actor cell found root = candidateRootFixedL mates actor (fiberComponent cell)
      (replace {p = \parent => LocatedActionOccurrence (OInsert actor parent (fiberComponent cell)) left} root
        (rawMetadataBirthAtPrefix name key world error value ne ke left left NoTransitions
          (currentBirthTraceAppendEmpty name key world error value left) alignedL empty actor cell found))

    0 fixedR : (actor : name) -> (cell : Fiber name key value world error) ->
      lookupFiber @{ne} actor (registry endR) = Just cell -> fiberParent cell = Root -> renameBackward rho actor = actor
    fixedR actor cell found root = candidateRootFixedR mates actor (fiberComponent cell)
      (replace {p = \parent => LocatedActionOccurrence (OInsert actor parent (fiberComponent cell)) right} root
        (rawMetadataBirthAtPrefix name key world error value ne ke right right NoTransitions
          (currentBirthTraceAppendEmpty name key world error value right) alignedR empty actor cell found))

    0 forward : (actor : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{ne} actor (leftFinalGenerations tree) = Just stamp ->
      (peer : RegistrationGeneration name ** (generationForward mapping stamp = peer,
        lookupCurrentGeneration @{ne} (renameForward rho actor) (rightFinalGenerations tree) = Just peer))
    forward actor stamp found = case currentBirthFromGenerationScan name key world error value ne left siteL (leftFinalGenerations tree)
        scanL actor stamp found of
      current => case candidateBirthForward mates actor (currentBirthParent current) (currentBirthComponent current) (currentLocatedBirth current) of
        (parent ** birth ** mapped) => case candidateCurrentOrRemoval ne ke right uniqueR scanR
            (renameForward rho actor) parent (currentBirthComponent current) birth of
          Left removed => void (candidateCurrentExcludesRemoval ne ke left alignedL empty uniqueL scanL actor stamp found
            (replace {p = \owner => LocatedActionOccurrence (ORemove owner) left} (renameLeftInverse rho actor)
              (candidateRemovalBackward mates (renameForward rho actor) removed)))
          Right retained => (locatedRegistrationGeneration birth **
            (trans (cong (generationForward mapping) (currentBirthStampExact current)) mapped, retained))

    0 backward : (actor : name) -> (stamp : RegistrationGeneration name) ->
      lookupCurrentGeneration @{ne} actor (rightFinalGenerations tree) = Just stamp ->
      (peer : RegistrationGeneration name ** (generationBackward mapping stamp = peer,
        lookupCurrentGeneration @{ne} (renameBackward rho actor) (leftFinalGenerations tree) = Just peer))
    backward actor stamp found = case currentBirthFromGenerationScan name key world error value ne right siteR (rightFinalGenerations tree)
        scanR actor stamp found of
      current => case candidateBirthBackward mates actor (currentBirthParent current) (currentBirthComponent current) (currentLocatedBirth current) of
        (parent ** birth ** mapped) => case candidateCurrentOrRemoval ne ke left uniqueL scanL
            (renameBackward rho actor) parent (currentBirthComponent current) birth of
          Left removed => void (candidateCurrentExcludesRemoval ne ke right alignedR empty uniqueR scanR actor stamp found
            (replace {p = \owner => LocatedActionOccurrence (ORemove owner) right} (renameRightInverse rho actor)
              (candidateRemovalForward mates (renameBackward rho actor) removed)))
          Right retained => (locatedRegistrationGeneration birth **
            (trans (cong (generationBackward mapping) (currentBirthStampExact current)) mapped, retained))
