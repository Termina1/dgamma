module DGamma.CP5CanonicalCatalogRoster

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalCatalogueTagSet
import DGamma.CP5CanonicalNativeTag
import DGamma.CP5L3R22StateAt
import DGamma.CP5L3R22RetainedStateAtStamp
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 disciplineTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {from, cut, end : SystemState name key value world error} -> {step : Transition from cut} -> {tail : Transitions cut end} ->
  RegistrationDiscipline protocol ne (MoreTransitions step tail) -> RegistrationDiscipline protocol ne tail
disciplineTail (RegistrationDisciplineStep _ _ _ later) = later

private
0 disciplineAtPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, cut, end : SystemState name key value world error} -> {whole : Transitions initial end} ->
  {rest : Transitions cut end} -> {site : Nat} -> {index : RegistrationIndexState name} ->
  L3R22IndexPrefix ne whole rest site index -> RegistrationDiscipline protocol ne whole -> RegistrationDiscipline protocol ne rest
disciplineAtPrefix (L3R22AtOrigin _) disc = disc
disciplineAtPrefix (L3R22PastOrdinary _ _ _ _ _ before) disc = disciplineTail (disciplineAtPrefix before disc)
disciplineAtPrefix (L3R22PastDeleted _ _ _ _ before) disc = disciplineTail (disciplineAtPrefix before disc)
disciplineAtPrefix (L3R22PastRetained _ _ _ _ before) disc = disciplineTail (disciplineAtPrefix before disc)

private
0 licenseAtHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {before, cut, end : SystemState name key value world error} ->
  (step : Transition before cut) -> {tail : Transitions cut end} ->
  RegistrationDiscipline protocol ne (MoreTransitions step tail) ->
  RegistrationStepDiscipline protocol ne (transitionAction step) before tail
licenseAtHead step (RegistrationDisciplineStep _ _ exact _) = exact

||| Native rank/yield provenance for a retained birth at its exact scanner
||| cut. This does not guess the stage from the birth's parent-local position.
export
0 catalogEntryAtRetainedBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  {event : RegistrationEvent name key world error value} ->
  RegistrationDiscipline protocol ne trace -> L3R22RetainedCut ne trace event -> CatalogEntry protocol (eventComponent event)
catalogEntryAtRetainedBirth {ne} {protocol} disc (MkL3R22RetainedCut _ _ start _ edge rest before exact _ _) =
  case replace {p = \action => RegistrationStepDiscipline protocol ne action start rest} exact
      (licenseAtHead edge (disciplineAtPrefix before disc)) of
    (yielded, _) => MkCatalogEntry (yieldTag yielded) (catalogYieldsComponent yielded)

||| Both actual origin tags are permitted at a candidate's checked source.
||| If the same component is catalogued under multiple tags we do not impose
||| the (generally unproved) equality of the two original stage assignments.
export
0 matchedCatalogEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  NativeEpisodeInputs protocol inputs -> (roster : GuardInputRoster ne ke left right inputs) ->
  (event : RegistrationEvent name key world error value) -> Elem event (rightChronology (retainedBirthChronologies roster)) ->
  List (CatalogEntry protocol (eventComponent event))
matchedCatalogEntries {protocol} native roster event present = case rightGuardBirthAt roster event present of
  (_ ** (leftCut, rightCut, matched)) =>
    [replace {p = CatalogEntry protocol} (matchedComponent matched)
      (catalogEntryAtRetainedBirth (replayDiscipline (nativeLeftReplay native)) leftCut),
     catalogEntryAtRetainedBirth (replayDiscipline (nativeRightReplay native)) rightCut]

private
0 retainedEntryYield : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  {event : RegistrationEvent name key world error value} -> (disc : RegistrationDiscipline protocol ne trace) ->
  (cut : L3R22RetainedCut ne trace event) ->
  (actual : ParentRegistrationYield protocol ne (eventParent event) (eventComponent event) (beforeBirth cut) **
    catalogTag (catalogEntryAtRetainedBirth disc cut) = yieldTag actual)
retainedEntryYield {ne} {protocol} disc (MkL3R22RetainedCut _ _ start _ edge rest before exact _ _) with
    (replace {p = \action => RegistrationStepDiscipline protocol ne action start rest} exact
      (licenseAtHead edge (disciplineAtPrefix before disc))) proof entry
  retainedEntryYield {ne} {protocol} disc (MkL3R22RetainedCut _ _ start _ edge rest before exact _ _) | (yielded, retired) =
    (yielded ** Refl)

export
0 retainedCatalogEntryUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
  {event : RegistrationEvent name key world error value} -> (discL, discR : RegistrationDiscipline protocol ne trace) ->
  (left, right : L3R22RetainedCut ne trace event) -> catalogEntryAtRetainedBirth discL left = catalogEntryAtRetainedBirth discR right
retainedCatalogEntryUnique {protocol} {ne} {event} discL discR left right =
  case (retainedEntryYield discL left, retainedEntryYield discR right) of
    ((yieldL ** tagL), (yieldR ** tagR)) => catalogEntryByTag _ _
      (trans tagL (trans (compare _ (justInjective (trans (sym (l3r22RetainedStateAtStamp left)) (l3r22RetainedStateAtStamp right))) yieldL yieldR) (sym tagR)))
  where
    0 compare : (cut : SystemState name key value world error) -> beforeBirth left = cut ->
      (actualL : ParentRegistrationYield protocol ne (eventParent event) (eventComponent event) (beforeBirth left)) ->
      (actualR : ParentRegistrationYield protocol ne (eventParent event) (eventComponent event) cut) -> yieldTag actualL = yieldTag actualR
    compare _ Refl actualL actualR = nativeYieldTagUnique actualL actualR

public export
0 entriesOfMatchedCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  NativeEpisodeInputs protocol inputs -> {event : RegistrationEvent name key world error value} ->
  (peer : RegistrationEvent name key world error value **
    (L3R22RetainedCut ne left peer, L3R22RetainedCut ne right event, RegistrationEventMatch (generatedGenerationBijection inputs) peer event)) ->
  List (CatalogEntry protocol (eventComponent event))
entriesOfMatchedCut {protocol} native (_ ** (leftCut, rightCut, matched)) =
  [replace {p = CatalogEntry protocol} (matchedComponent matched)
    (catalogEntryAtRetainedBirth (replayDiscipline (nativeLeftReplay native)) leftCut),
   catalogEntryAtRetainedBirth (replayDiscipline (nativeRightReplay native)) rightCut]

export
0 matchedCatalogReadsCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (cap : NativeEpisodeInputs protocol inputs) -> (roster : GuardInputRoster ne ke left right inputs) ->
  (event : RegistrationEvent name key world error value) -> (member : Elem event (rightChronology (retainedBirthChronologies roster))) ->
  matchedCatalogEntries cap roster event member = entriesOfMatchedCut cap (rightGuardBirthAt roster event member)
matchedCatalogReadsCuts cap roster event member with (rightGuardBirthAt roster event member)
  matchedCatalogReadsCuts cap roster event member | (_ ** (_, _, _)) = Refl
