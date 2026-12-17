module DGamma.CP5NativeCandidateScan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryLifecycleCore
import DGamma.CP4ParentSafety
import DGamma.CP5CanonicalScopeOrder
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R7YieldInstalled
import DGamma.CP5L3R22GeneratedOpeningKeys
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5O20ActivationPositionStepSpike
import DGamma.CP5O20DiscardedSelectionCoverageSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| For a closing-free trace from an empty origin, each authentic suffix
||| has no Unload at any actor. This follows from the actual earlier Begin of
||| an Unload, not from its presence or absence in a proposed action word.
export
0 candidateNoUnload :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, cut, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  ReplayInvariantBundle name key world error value protocol ne ke tape -> NoClosingEpisodes name key world error value ne ke tape ->
  (prior : Transitions initial cut) -> (rest : Transitions cut end) -> appendTransitions prior rest = tape ->
  (actor : name) -> NoParentUnload actor rest
candidateNoUnload capital noClose prior NoTransitions split actor = NoParentUnloadEnd
candidateNoUnload {name} {key} {world} {error} {value} {ne} {ke} {tape} capital noClose prior (MoreTransitions edge rest) split actor =
  NoParentUnloadStep edge rest reject (candidateNoUnload capital noClose
    (appendTransitions prior (MoreTransitions edge NoTransitions)) rest
    (trans (appendTransitionsAssociative prior (MoreTransitions edge NoTransitions) rest) split) actor)
  where
    0 reject : transitionAction edge = LUnload actor -> Void
    reject exact = o20ClosingFreeRejectsLocatedUnload name key world error value ne ke tape
      (replayAligned capital) (replayInitialEmpty capital) noClose actor
      (MkLocatedActionOccurrence _ _ prior edge rest exact split)

private
0 markerLookupHead : {name : Type} -> (ne : DecEq name) -> (actor : name) -> (fresh : RegistrationActivation name) ->
  (rows : List (name, RegistrationActivation name)) -> lookupParentActivation @{ne} actor ((actor, fresh) :: rows) = Just fresh
markerLookupHead ne actor fresh rows with (decEq @{ne} actor actor)
  markerLookupHead ne actor fresh rows | Yes Refl = Refl
  markerLookupHead ne actor fresh rows | No notSame = void (notSame Refl)

private
0 markerPutSelf : {name : Type} -> (ne : DecEq name) -> (actor : name) -> (fresh : RegistrationActivation name) ->
  (rows : List (name, RegistrationActivation name)) ->
  lookupParentActivation @{ne} actor (putParentActivation @{ne} actor fresh rows) = Just fresh
markerPutSelf ne actor fresh [] with (decEq @{ne} actor actor)
  markerPutSelf ne actor fresh [] | Yes Refl = Refl
  markerPutSelf ne actor fresh [] | No notSame = void (notSame Refl)
markerPutSelf ne actor fresh ((other, old) :: rest) with (decEq @{ne} actor other) proof branch
  markerPutSelf ne actor fresh ((actor, old) :: rest) | Yes Refl = markerLookupHead ne actor fresh rest
  markerPutSelf ne actor fresh ((other, old) :: rest) | No notSame = rewrite branch in markerPutSelf ne actor fresh rest

private
0 markerPutOther : {name : Type} -> (ne : DecEq name) -> (query, actor : name) -> Not (query = actor) ->
  (fresh : RegistrationActivation name) -> (rows : List (name, RegistrationActivation name)) ->
  lookupParentActivation @{ne} query (putParentActivation @{ne} actor fresh rows) = lookupParentActivation @{ne} query rows
markerPutOther ne query actor apart fresh [] with (decEq @{ne} query actor)
  markerPutOther ne query actor apart fresh [] | Yes same = void (apart same)
  markerPutOther ne query actor apart fresh [] | No different = Refl
markerPutOther ne query actor apart fresh ((other, old) :: rest) with (decEq @{ne} actor other)
  markerPutOther ne query actor apart fresh ((actor, old) :: rest) | Yes Refl with (decEq @{ne} query actor)
    markerPutOther ne query actor apart fresh ((actor, old) :: rest) | Yes Refl | Yes same = void (apart same)
    markerPutOther ne query actor apart fresh ((actor, old) :: rest) | Yes Refl | No different = Refl
  markerPutOther ne query actor apart fresh ((other, old) :: rest) | No different with (decEq @{ne} query other)
    markerPutOther ne query actor apart fresh ((query, old) :: rest) | No different | Yes Refl = Refl
    markerPutOther ne query actor apart fresh ((other, old) :: rest) | No different | No also = markerPutOther ne query actor apart fresh rest

private
0 markerDeleteOther : {name : Type} -> (ne : DecEq name) -> (query, actor : name) -> Not (query = actor) ->
  (rows : List (name, RegistrationActivation name)) ->
  lookupParentActivation @{ne} query (deleteParentActivation @{ne} actor rows) = lookupParentActivation @{ne} query rows
markerDeleteOther ne query actor apart [] = Refl
markerDeleteOther ne query actor apart ((other, old) :: rest) with (decEq @{ne} actor other)
  markerDeleteOther ne query actor apart ((actor, old) :: rest) | Yes Refl with (decEq @{ne} query actor)
    markerDeleteOther ne query actor apart ((actor, old) :: rest) | Yes Refl | Yes same = void (apart same)
    markerDeleteOther ne query actor apart ((actor, old) :: rest) | Yes Refl | No different = Refl
  markerDeleteOther ne query actor apart ((other, old) :: rest) | No different with (decEq @{ne} query other)
    markerDeleteOther ne query actor apart ((query, old) :: rest) | No different | Yes Refl = Refl
    markerDeleteOther ne query actor apart ((other, old) :: rest) | No different | No also = markerDeleteOther ne query actor apart rest

private
0 InstalledMarkers :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  SystemState name key value world error -> RegistrationIndexState name -> Type
InstalledMarkers ne state index = (actor : name) -> installedAt @{ne} actor state = True ->
  (marker : RegistrationActivation name ** lookupParentActivation @{ne} actor (indexedParentActivations index) = Just marker)

private
0 markerAtBegin :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (site : Nat) -> (actor, query : name) -> (index : RegistrationIndexState name) ->
  (stamp : RegistrationGeneration name) -> lookupCurrentGeneration @{ne} actor (indexedLiveGenerations index) = Just stamp ->
  Either (query = actor) (marker : RegistrationActivation name ** lookupParentActivation @{ne} query (indexedParentActivations index) = Just marker) ->
  (marker : RegistrationActivation name ** lookupParentActivation @{ne} query
    (indexedParentActivations (advanceRegistrationIndex @{ne} site (the (Action name key value world error) (LBegin actor)) index)) = Just marker)
markerAtBegin ne site actor query (MkRegistrationIndexState live markers counts deleted) stamp current choice =
  rewrite current in case choice of
    Left Refl => (MkRegistrationActivation stamp site ** markerPutSelf ne actor (MkRegistrationActivation stamp site) markers)
    Right (marker ** found) => case decEq @{ne} query actor of
      Yes Refl => (MkRegistrationActivation stamp site ** markerPutSelf ne actor (MkRegistrationActivation stamp site) markers)
      No apart => (marker ** trans (markerPutOther ne query actor apart (MkRegistrationActivation stamp site) markers) found)

private
0 beforeStillInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (query : name) -> {before, afterState : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState) ->
  Not (action = LBegin query) -> installedAt @{ne} query afterState = True -> installedAt @{ne} query before = True
beforeStillInstalled ne ke query {before} {afterState} action tag checked notBegin installedAfter =
  case installationEvolutionStep ne ke query action tag before afterState checked of
    RemainedUninstalled _ absent => void (absurd (trans (sym absent) installedAfter))
    RemainedInstalled already _ => already
    OpenedInstallation => void (notBegin Refl)
    ClosedInstallation => void (absurd (trans (sym (snd (snd (lUnloadBoundary ne ke query before afterState LUnloadTag
      (checkedActionProjects ne ke (LUnload query) before afterState LUnloadTag checked))))) installedAfter))

private
0 markerAfterOrdinary :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (site : Nat) -> (index : RegistrationIndexState name) -> {before, afterState : SystemState name key value world error} ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, afterState)) ->
  (0 beginLive : (actor : name) -> action = LBegin actor ->
    (stamp : RegistrationGeneration name ** lookupCurrentGeneration @{ne} actor (indexedLiveGenerations index) = Just stamp)) ->
  InstalledMarkers ne before index -> InstalledMarkers ne afterState (advanceRegistrationIndex @{ne} site action index)
markerAfterOrdinary ne ke site (MkRegistrationIndexState live markers counts deleted) (OInsert child Root component) tag checked _ old query installedAfter =
  old query (beforeStillInstalled ne ke query (OInsert child Root component) tag checked (\Refl impossible) installedAfter)
markerAfterOrdinary ne ke site (MkRegistrationIndexState live markers counts deleted) (OInsert child (ChildOf parent) component) tag checked _ old query installedAfter =
  old query (beforeStillInstalled ne ke query (OInsert child (ChildOf parent) component) tag checked (\Refl impossible) installedAfter)
markerAfterOrdinary ne ke site index (ORetire actor) tag checked _ old query installedAfter =
  old query (beforeStillInstalled ne ke query (ORetire actor) tag checked (\Refl impossible) installedAfter)
markerAfterOrdinary ne ke site (MkRegistrationIndexState live markers counts deleted) {before} {afterState} (ORemove actor) tag checked _ old query installedAfter =
  case decEq @{ne} query actor of
    Yes Refl => void (absurd (trans (sym (removedGone (removeTargetIsAbsent ne ke actor before afterState tag
      (checkedActionProjects ne ke (ORemove actor) before afterState tag checked)))) installedAfter))
    No apart => case old query (beforeStillInstalled ne ke query (ORemove actor) tag checked (\Refl impossible) installedAfter) of
      (marker ** found) => (marker ** trans (markerDeleteOther ne query actor apart markers) found)
  where
    0 removedGone : lookupFiber @{ne} {name} {key} {world} {error} {value} actor (registry afterState) = Nothing ->
      installedAt @{ne} actor afterState = False
    removedGone absent = rewrite absent in Refl
markerAfterOrdinary ne ke site index (LBegin actor) tag checked beginLive old query installedAfter =
  case beginLive actor Refl of
    (stamp ** found) => markerAtBegin ne site actor query index stamp found alternative
  where
    0 alternative : Either (query = actor) (marker : RegistrationActivation name ** lookupParentActivation @{ne} query (indexedParentActivations index) = Just marker)
    alternative = case decEq @{ne} query actor of
      Yes same => Left same
      No apart => Right (old query (beforeStillInstalled ne ke query (LBegin actor) tag checked (\Refl => apart Refl) installedAfter))
markerAfterOrdinary ne ke site index (LAdvance actor) tag checked _ old query installedAfter =
  old query (beforeStillInstalled ne ke query (LAdvance actor) tag checked (\Refl impossible) installedAfter)
markerAfterOrdinary ne ke site index (LDivert actor) tag checked _ old query installedAfter =
  old query (beforeStillInstalled ne ke query (LDivert actor) tag checked (\Refl impossible) installedAfter)
markerAfterOrdinary ne ke site index (LLeave actor) tag checked _ old query installedAfter =
  old query (beforeStillInstalled ne ke query (LLeave actor) tag checked (\Refl impossible) installedAfter)
markerAfterOrdinary ne ke site (MkRegistrationIndexState live markers counts deleted) {before} {afterState} (LUnload actor) tag checked _ old query installedAfter =
  case decEq @{ne} query actor of
    Yes Refl => void (absurd (trans (sym (snd (snd (lUnloadBoundary ne ke actor before afterState tag
      (checkedActionProjects ne ke (LUnload actor) before afterState tag checked))))) installedAfter))
    No apart => case old query (beforeStillInstalled ne ke query (LUnload actor) tag checked (\Refl impossible) installedAfter) of
      (marker ** found) => (marker ** trans (markerDeleteOther ne query actor apart markers) found)

private
0 checkedBeginGeneration :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, cut, next, end : SystemState name key value world error} ->
  {tape : Transitions initial end} -> {rest : Transitions next end} ->
  {site : Nat} -> {index : RegistrationIndexState name} ->
  ReplayInvariantBundle name key world error value protocol ne ke tape ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action cut = Just (tag, next)) ->
  L3R22IndexPrefix ne tape {current = cut} (MoreTransitions (Fired {before = cut} {afterState = next} ne ke action tag checked) rest) site index ->
  (actor : name) -> action = LBegin actor ->
  (stamp : RegistrationGeneration name ** lookupCurrentGeneration @{ne} actor (indexedLiveGenerations index) = Just stamp)
checkedBeginGeneration {name} {key} {world} {error} {value} {ne} {ke} {tape} {rest} {site} {index} {cut} {next}
    capital (LBegin actor) tag checked consumed actor Refl =
  case l3r22ReadLivePrefix consumed of
    (prior ** (split, _, scan)) => case lifecycleOwnerPresent ne ke (LBegin actor) Refl cut next tag
      (checkedActionProjects ne ke (LBegin actor) cut next tag checked) of
        (fiber ** found) => currentDomainFromEmptyScan name key world error value ne ke prior site (indexedLiveGenerations index) scan
          (fst (alignedAppendSplit prior (MoreTransitions (Fired ne ke (LBegin actor) tag checked) rest)
            (replace {p = AlignedTransitions name key world error value ne ke} (sym split) (replayAligned capital))))
          (replayInitialEmpty capital) actor fiber found

private
0 eventActivation :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (site : Nat) -> (index : RegistrationIndexState name) -> (child, parent : name) -> (component : Component key value world error) ->
  eventParentActivation (registrationEventAt @{ne} site index child parent component) =
  lookupParentActivation @{ne} parent (indexedParentActivations index)
eventActivation ne site (MkRegistrationIndexState _ _ _ _) child parent component = Refl

private
0 keptMarkers :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {before, afterState : SystemState name key value world error} ->
  (site : Nat) -> (index : RegistrationIndexState name) -> (child, parent : name) -> (component : Component key value world error) ->
  (ke : DecEq key) -> (tag : RuleTag) ->
  checkedApplyAction @{ne} @{ke} (OInsert child (ChildOf parent) component) before = Just (tag, afterState) ->
  InstalledMarkers ne before index -> InstalledMarkers ne afterState (advanceSurvivingRegistrationIndex @{ne} site child parent component index)
keptMarkers {ne} site index child parent component ke tag checked markers actor installedAfter =
  case markers actor (beforeStillInstalled ne ke actor (OInsert child (ChildOf parent) component) tag checked (\Refl impossible) installedAfter) of
    (activation ** found) => (activation ** trans (cong (lookupParentActivation @{ne} actor)
      (l3r22GeneratedOpeningKeys ne site child parent component index)) found)

private
0 scanClosingFreeSuffix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, cut, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  (capital : ReplayInvariantBundle name key world error value protocol ne ke tape) ->
  (0 noClose : NoClosingEpisodes name key world error value ne ke tape) ->
  (rest : Transitions cut end) -> {site : Nat} -> {index : RegistrationIndexState name} ->
  AlignedTransitions name key world error value ne ke rest -> RegistrationDiscipline protocol ne rest ->
  L3R22IndexPrefix ne tape rest site index -> InstalledMarkers ne cut index ->
  (finalIndex : RegistrationIndexState name ** events : List (RegistrationEvent name key world error value) **
    O20NativeActivationScan ne site index rest finalIndex events)
scanClosingFreeSuffix {index} cap noClose NoTransitions AlignedEnd RegistrationDisciplineEnd prior markers =
  (index ** [] ** O20ActivationScanEnd)
scanClosingFreeSuffix {name} {key} {world} {error} {value} {ne} {ke} {protocol} {cut} {tape} cap noClose
    (MoreTransitions {middle = next} (Fired ne ke action tag checked) tail) {site} {index = MkRegistrationIndexState live markerRows counts discarded}
    (AlignedStep action tag checked tail aligned) (RegistrationDisciplineStep _ tail discipline licensed) prior markers =
  inspect action Refl discipline
  where
    0 current : Transition cut next
    current = Fired ne ke action tag checked

    0 asOrdinary : (observed : Action name key value world error) -> (0 shape : action = observed) ->
      isGeneratedRegistrationAction observed = False ->
      (finalIndex : RegistrationIndexState name ** events : List (RegistrationEvent name key world error value) **
        O20NativeActivationScan ne site (MkRegistrationIndexState live markerRows counts discarded) (MoreTransitions current tail) finalIndex events)
    asOrdinary _ Refl ordinary = case scanClosingFreeSuffix cap noClose tail aligned licensed
        (L3R22PastOrdinary action current tail Refl ordinary prior)
        (markerAfterOrdinary ne ke site (MkRegistrationIndexState live markerRows counts discarded) action tag checked (checkedBeginGeneration cap action tag checked prior) markers) of
      (finalIndex ** events ** scanned) => (finalIndex ** events ** O20ActivationScanOrdinary action current tail Refl ordinary scanned)

    0 inspect : (observed : Action name key value world error) -> (0 shape : action = observed) ->
      RegistrationStepDiscipline protocol ne observed cut tail ->
      (finalIndex : RegistrationIndexState name ** events : List (RegistrationEvent name key world error value) **
        O20NativeActivationScan ne site (MkRegistrationIndexState live markerRows counts discarded) (MoreTransitions current tail) finalIndex events)
    inspect (OInsert child Root component) shape _ = asOrdinary (OInsert child Root component) shape Refl
    inspect (OInsert child (ChildOf parent) component) shape (yielded, _) =
      case markers parent (l3r7YieldInstalled yielded) of
        (activation ** found) => case l3r22ReadLivePrefix prior of
          (earlier ** (split, _, _)) => generated child parent component shape
            (MkSurvivingRegistration activation (trans (eventActivation ne site (MkRegistrationIndexState live markerRows counts discarded) child parent component) found)
              (candidateNoUnload cap noClose (appendTransitions earlier (MoreTransitions current NoTransitions)) tail
                (trans (appendTransitionsAssociative earlier (MoreTransitions current NoTransitions) tail) split) parent))
      where
        0 generated : (child, parent : name) -> (component : Component key value world error) ->
          (0 shape : action = OInsert child (ChildOf parent) component) ->
          SurvivingRegistration (registrationEventAt @{ne} site (MkRegistrationIndexState live markerRows counts discarded) child parent component) tail ->
          (finalIndex : RegistrationIndexState name ** events : List (RegistrationEvent name key world error value) **
            O20NativeActivationScan ne site (MkRegistrationIndexState live markerRows counts discarded) (MoreTransitions current tail) finalIndex events)
        generated child parent component shape kept = case scanClosingFreeSuffix cap noClose tail aligned licensed
            (L3R22PastRetained current tail shape kept prior) (keptMarkers site (MkRegistrationIndexState live markerRows counts discarded) child parent component ke tag
              (replace {p = \a => checkedApplyAction @{ne} @{ke} a cut = Just (tag, next)} shape checked) markers) of
          (finalIndex ** events ** scanned) =>
            (finalIndex ** registrationEventAt @{ne} site (MkRegistrationIndexState live markerRows counts discarded) child parent component :: events **
              O20ActivationScanRetained current tail shape kept scanned)
    inspect (ORetire actor) shape _ = asOrdinary (ORetire actor) shape Refl
    inspect (ORemove actor) shape _ = asOrdinary (ORemove actor) shape Refl
    inspect (LBegin actor) shape _ = asOrdinary (LBegin actor) shape Refl
    inspect (LAdvance actor) shape _ = asOrdinary (LAdvance actor) shape Refl
    inspect (LDivert actor) shape _ = asOrdinary (LDivert actor) shape Refl
    inspect (LLeave actor) shape _ = asOrdinary (LLeave actor) shape Refl
    inspect (LUnload actor) shape _ = asOrdinary (LUnload actor) shape Refl

||| Derive a complete retained native registration scan of any actual
||| closing-free tape from the empty origin. A generated birth uses the
||| parent's live marker from its checked Begin and exact licensed iterator
||| cursor. Since its parent cannot Unload in the suffix, it is retained.
export
0 scanClosingFreeCandidate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> (tape : Transitions initial end) ->
  (capital : ReplayInvariantBundle name key world error value protocol ne ke tape) ->
  NoClosingEpisodes name key world error value ne ke tape ->
  (finalIndex : RegistrationIndexState name ** events : List (RegistrationEvent name key world error value) **
    O20NativeActivationScan ne 0 emptyRegistrationIndex tape finalIndex events)
scanClosingFreeCandidate {ne} {initial} tape capital noClose =
  scanClosingFreeSuffix capital noClose tape (replayAligned capital) (replayDiscipline capital) (L3R22AtOrigin tape)
    (\actor, installedNow => void (absurd (trans (sym (emptyRegistryUninstalled ne actor initial (replayInitialEmpty capital))) installedNow)))
