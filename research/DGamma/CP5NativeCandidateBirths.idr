module DGamma.CP5NativeCandidateBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22LocateCutBirth
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23PhysicalClassification
import DGamma.CP5L3R39ClassifyExactBirth
import DGamma.CP5L3R68RootBirthImage
import DGamma.CP5NativeCandidateScan
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 noParentUnloadReject : {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} -> {actor : name} ->
  NoParentUnload actor tape -> ActionOccurs (LUnload actor) tape -> Void
noParentUnloadReject (NoParentUnloadStep _ _ reject _) (ActionOccursHere _ _ label) = reject label
noParentUnloadReject (NoParentUnloadStep _ _ _ rest) (ActionOccursLater _ _ occurrence) = noParentUnloadReject rest occurrence

private
0 allRetained : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReplayInvariantBundle name key world error value protocol ne ke tape -> NoClosingEpisodes name key world error value ne ke tape ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component tape) ->
  (event : RegistrationEvent name key world error value **
    (Elem event events, eventChild event = actor, eventParent event = parent,
     eventComponent event = component, eventChildGeneration event = registrationGeneration birth))
allRetained {actor} {parent} {component} cap noClose scan birth = case l3r39ClassifyExactBirth scan birth of
  Left retained => retained
  Right (MkL3R23ClosingCut (MkRegistrationIndexState _ _ _ _) _ _ edge rest scanned _ closed) =>
    case l3r22ReadLivePrefix scanned of
      (prior ** (split, _, _)) => void (noParentUnloadReject
        (candidateNoUnload cap noClose (appendTransitions prior (MoreTransitions edge NoTransitions)) rest
          (trans (appendTransitionsAssociative prior (MoreTransitions edge NoTransitions) rest) split) parent)
        (deletedParentEpisodeCloses closed))

||| Raw birth names agree with the historical stamp map at every physical
||| retained birth, not just at the names used by currently Active rows.
public export
0 BirthOwnerCoordinates : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> Transitions initial end ->
  (name -> name) -> (RegistrationGeneration name -> RegistrationGeneration name) -> Type
BirthOwnerCoordinates tape raw generation = (actor : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> (born : LocatedActionOccurrence (OInsert actor parent component) tape) ->
  generationName (generation (locatedRegistrationGeneration born)) = raw actor
private
0 generatedActionStamp : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component tape) ->
  locatedRegistrationGeneration (generatedRegistrationActionOccurrence birth) = registrationGeneration birth
generatedActionStamp (MkLocatedGeneratedRegistration _ _ _ _ _ _ _) = Refl

private
0 actionToGenerated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert actor (ChildOf parent) component) tape) ->
  (physical : LocatedGeneratedRegistration actor parent component tape ** registrationGeneration physical = locatedRegistrationGeneration birth)
actionToGenerated (MkLocatedActionOccurrence first cut before edge afterState same split) =
  (MkLocatedGeneratedRegistration first cut before edge afterState same split ** Refl)

private
0 installImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {sourceStamp : RegistrationGeneration name} -> {rawName, seen : name} -> {parent : Parent name} ->
  {component, observed : Component key value world error} ->
  (peer : LocatedActionOccurrence (OInsert seen parent observed) tape) ->
  sourceStamp = locatedRegistrationGeneration peer -> generationName sourceStamp = rawName -> observed = component ->
  (target : LocatedActionOccurrence (OInsert rawName parent component) tape ** sourceStamp = locatedRegistrationGeneration target)
installImage {sourceStamp} {tape} {parent} {seen} {rawName} {observed} {component} peer mapped owner literal =
  replace {p = \subject => (target : LocatedActionOccurrence (OInsert (fst subject) parent (snd subject)) tape **
    sourceStamp = locatedRegistrationGeneration target)}
    (cong2 (,) (trans (sym (cong generationName mapped)) owner) literal) (peer ** mapped)

||| Select an actual counterpart of any historical birth in two closing-free
||| traces. Root occurrences follow their literal input slots; generated
||| occurrences follow the exact retained scan row and its mapped stamp.
export
0 readCandidateBirthPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (mapping : RegistrationGenerationBijection name) -> (raw : name -> name) ->
  {indexL, indexR : RegistrationIndexState name} -> {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  ReplayInvariantBundle name key world error value protocol ne ke left -> NoClosingEpisodes name key world error value ne ke left ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left indexL eventsL -> O20NativeActivationScan ne 0 emptyRegistrationIndex right indexR eventsR ->
  ((event : RegistrationEvent name key world error value) -> Elem event eventsL ->
    (peer : RegistrationEvent name key world error value ** (Elem peer eventsR, RegistrationEventMatch mapping event peer))) ->
  ExternalRootBirthCorrespondence mapping 0 left 0 right -> BirthOwnerCoordinates left raw (generationForward mapping) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (born : LocatedActionOccurrence (OInsert actor parent component) left) ->
  (targetParent : Parent name ** peer : LocatedActionOccurrence (OInsert (raw actor) targetParent component) right **
    generationForward mapping (locatedRegistrationGeneration born) = locatedRegistrationGeneration peer)
readCandidateBirthPeer {name} {key} {world} {error} {value} mapping raw cap noClose scanL scanR pair roots coord actor Root component born =
  case l3r68RootBirthImage roots (MkCurrentGenerationBirth Root component born Refl) Refl of
    (peer ** mapped) => case installImage peer mapped (coord actor Root component born) Refl of
      (target ** exact) => (Root ** target ** exact)
readCandidateBirthPeer {name} {key} {world} {error} {value} mapping raw cap noClose scanL scanR pair roots coord actor (ChildOf parent) component born =
  case actionToGenerated born of
    (birth ** stamped) => case allRetained cap noClose scanL birth of
      (event ** (inLeft, _, _, sameComponent, actualStamp)) => case pair event inLeft of
        (matched ** (inRight, relation)) => case l3r22LocateCutBirth (l3r22LocateRetainedCut scanR matched inRight) of
          (targetBirth ** (targetStamp, _)) => case installImage (generatedRegistrationActionOccurrence targetBirth)
            (trans (cong (generationForward mapping) (sym (trans actualStamp stamped)))
              (trans (matchedChildGeneration relation) (trans targetStamp (sym (generatedActionStamp targetBirth)))))
            (coord actor (ChildOf parent) component born) (trans (sym (matchedComponent relation)) sameComponent) of
              (target ** exact) => (ChildOf (eventParent matched) ** target ** exact)

||| A root's actual historical peer has literally the same external owner.
||| Thus a raw map coherent on birth stamps fixes roots even if removed.
export
0 candidateRootCoordinatesFixed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {startL, endL, startR, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} ->
  (mapping : RegistrationGenerationBijection name) -> (raw : name -> name) ->
  ExternalRootBirthCorrespondence mapping 0 left 0 right -> BirthOwnerCoordinates left raw (generationForward mapping) ->
  (actor : name) -> (component : Component key value world error) ->
  LocatedActionOccurrence (OInsert actor Root component) left -> raw actor = actor
candidateRootCoordinatesFixed mapping raw roots coord actor component born =
  case l3r68RootBirthImage roots (MkCurrentGenerationBirth Root component born Refl) Refl of
    (peer ** mapped) => trans (sym (coord actor Root component born)) (cong generationName mapped)

||| Reify an actual child insertion as its precise row of a closing-free
||| native scan. The result includes its physical birth stamp.
export
0 candidateRegistrationRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  ReplayInvariantBundle name key world error value protocol ne ke tape -> NoClosingEpisodes name key world error value ne ke tape ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert actor (ChildOf parent) component) tape) ->
  (event : RegistrationEvent name key world error value **
    (Elem event events, eventChild event = actor, eventParent event = parent,
     eventComponent event = component, eventChildGeneration event = locatedRegistrationGeneration birth))
candidateRegistrationRow cap noClose scan born = case actionToGenerated born of
  (birth ** stamped) => case allRetained cap noClose scan birth of
    (event ** (found, actorExact, parentExact, componentExact, exact)) =>
      (event ** (found, actorExact, parentExact, componentExact, trans exact stamped))
