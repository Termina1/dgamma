module DGamma.CP5NativeCandidateSiteRegistrations

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22LocateCutBirth
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22ParentBirthBeforeMarker
import DGamma.CP5L3R22ParentBoundary
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22ParentSpan
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingBegin
import DGamma.CP5NativeCandidateBirths
import DGamma.CP5NativeCandidateOpenings
import DGamma.CP5NativeCandidateRegistrations
import DGamma.CP5NativeCandidateSiteMap
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 eventParentBorn :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  AlignedTransitions name key world error value ne ke tape -> O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (marker : RegistrationActivation name ** (eventParentActivation event = Just marker,
    CurrentGenerationBirth name key world error value tape (eventParent event) (activationParentGeneration marker)))
eventParentBorn {name} {key} {world} {error} {value} {tape} aligned scanned event member =
  case l3r22SurvivingBegin aligned scanned event member of
    (cut ** opened) => case l3r22ParentBirthBeforeMarker opened of
      (prior ** (split, birth)) => (survivingActivation (retainedAtCut cut) **
        (survivingActivationPresent (retainedAtCut cut), widen prior (MoreTransitions (markerEdge opened) (markerTail opened)) split birth))
  where
    0 widen : {at : SystemState name key value world error} ->
      (prior : Transitions initial at) -> (later : Transitions at end) -> appendTransitions prior later = tape ->
      {stamp : RegistrationGeneration name} -> CurrentGenerationBirth name key world error value prior (eventParent event) stamp ->
      CurrentGenerationBirth name key world error value tape (eventParent event) stamp
    widen prior later split {stamp} (MkCurrentGenerationBirth role component born stampAt) =
      replace {p = \run => CurrentGenerationBirth name key world error value run (eventParent event) stamp} split
        (MkCurrentGenerationBirth role component (beforeCutOccurrence name key world error value prior later
          (OInsert (eventParent event) role component) born)
          (trans stampAt (cong (MkRegistrationGeneration (eventParent event))
            (sym (beforeCutOccurrenceOrdinal name key world error value prior later (OInsert (eventParent event) role component) born)))))
private
0 generatedActionStamp : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component tape) ->
  locatedRegistrationGeneration (generatedRegistrationActionOccurrence birth) = registrationGeneration birth
generatedActionStamp (MkLocatedGeneratedRegistration _ _ _ _ _ _ _) = Refl

export
0 siteBirthRow :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {indexL, indexR : RegistrationIndexState name} -> {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left indexL eventsL -> O20NativeActivationScan ne 0 emptyRegistrationIndex right indexR eventsR ->
  ReplayInvariantBundle name key world error value protocol ne ke right -> NoClosingEpisodes name key world error value ne ke right ->
  (move : Nat -> Nat) -> ({act : Action name key value world error} -> (before : LocatedActionOccurrence act left) ->
    (afterState : LocatedActionOccurrence act right ** move (locatedActionOrdinal before) = locatedActionOrdinal afterState)) ->
  (event : RegistrationEvent name key world error value) -> Elem event eventsL ->
  (peer : RegistrationEvent name key world error value **
    (Elem peer eventsR, eventChild peer = eventChild event, eventParent peer = eventParent event, eventComponent peer = eventComponent event,
     moveBirthOrdinal move (eventChildGeneration event) = eventChildGeneration peer))
siteBirthRow scanL scanR capR noCloseR move image event member =
  case l3r22LocateCutBirth (l3r22LocateRetainedCut scanL event member) of
    (birth ** (stamp, _)) => case image (generatedRegistrationActionOccurrence birth) of
      (target ** mapped) => case candidateRegistrationRow capR noCloseR scanR target of
        (peer ** (found, actorExact, parentExact, componentExact, targetStamp)) =>
          (peer ** (found, actorExact, parentExact, componentExact,
            trans (cong (moveBirthOrdinal move) (trans stamp (sym (generatedActionStamp birth))))
              (trans (cong (MkRegistrationGeneration (eventChild event)) mapped) (sym targetStamp))))

private
0 parentStampAtSites :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (sites : LiteralSiteReplay left right) -> UniqueRawNameInsertions name key world error value ne ke right ->
  {ownerL, ownerR : name} -> ownerL = ownerR -> {stampL, stampR : RegistrationGeneration name} ->
  CurrentGenerationBirth name key world error value left ownerL stampL ->
  CurrentGenerationBirth name key world error value right ownerR stampR ->
  generationForward (generationThroughSites (literalSiteMap sites)) stampL = stampR
parentStampAtSites sites uniqueR {ownerL} Refl leftBirth rightBirth = case locatedPeer sites (currentLocatedBirth leftBirth) of
  (peer ** mapped) => trans (cong (moveBirthOrdinal (renameForward (literalSiteMap sites))) (currentBirthStampExact leftBirth))
    (trans (cong (MkRegistrationGeneration ownerL) (trans mapped
      (uniqueInsertionPosition uniqueR ownerL (currentBirthParent leftBirth) (currentBirthParent rightBirth)
        (currentBirthComponent leftBirth) (currentBirthComponent rightBirth) peer (currentLocatedBirth rightBirth))))
      (sym (currentBirthStampExact rightBirth)))

private
0 retainElement : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> {y : b} -> Elem y (map f xs) ->
  (x : a ** (Elem x xs, f x = y))
retainElement f (_ :: _) Here = (_ ** (Here, Refl))
retainElement f (_ :: rest) (There later) = case retainElement f rest later of
  (x ** (member, exact)) => (x ** (There member, exact))

private
0 moveReadsOrdinal : {name : Type} -> (f : Nat -> Nat) -> (stamp : RegistrationGeneration name) ->
  generationBirthOrdinal (moveBirthOrdinal f stamp) = f (generationBirthOrdinal stamp)
moveReadsOrdinal f (MkRegistrationGeneration actor site) = Refl

private
nativeEventSite : {name, key, world, error : Type} -> {value : key -> Type} -> RegistrationEvent name key world error value -> Nat
nativeEventSite event = generationBirthOrdinal (eventChildGeneration event)

private
0 countSiteBirths :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {indexL, indexR : RegistrationIndexState name} -> {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  (sites : LiteralSiteReplay left right) ->
  (capL : ReplayInvariantBundle name key world error value protocol ne ke left) ->
  (capR : ReplayInvariantBundle name key world error value protocol ne ke right) ->
  NoClosingEpisodes name key world error value ne ke left -> NoClosingEpisodes name key world error value ne ke right ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left indexL eventsL -> O20NativeActivationScan ne 0 emptyRegistrationIndex right indexR eventsR ->
  length eventsL = length eventsR
countSiteBirths {name} {key} {world} {error} {value} {eventsL} {eventsR} sites capL capR noCloseL noCloseR scanL scanR =
  trans (sym (lengthMap {f = (renameForward (literalSiteMap sites) . nativeEventSite)} eventsL)) (trans (antisymmetric
    (nativeFiniteLengthBound (map (renameForward (literalSiteMap sites) . nativeEventSite) eventsL) (map nativeEventSite eventsR) uniqueL (nativeBirthOrdinalsDistinct scanR) forward)
    (nativeFiniteLengthBound (map nativeEventSite eventsR) (map (renameForward (literalSiteMap sites) . nativeEventSite) eventsL) (nativeBirthOrdinalsDistinct scanR) uniqueL backward))
    (lengthMap {f = nativeEventSite} eventsR))
  where
    0 inj : {0 a, b : Nat} -> renameForward (literalSiteMap sites) a = renameForward (literalSiteMap sites) b -> a = b
    inj {a} {b} same = trans (sym (renameLeftInverse (literalSiteMap sites) a))
      (trans (cong (renameBackward (literalSiteMap sites)) same) (renameLeftInverse (literalSiteMap sites) b))

    0 uniqueL : UniqueKeys (map (renameForward (literalSiteMap sites) . nativeEventSite) eventsL)
    uniqueL = replace {p = UniqueKeys} (mapFusion (renameForward (literalSiteMap sites)) nativeEventSite eventsL)
      (nativeFiniteMapDistinct (renameForward (literalSiteMap sites)) inj (map nativeEventSite eventsL) (nativeBirthOrdinalsDistinct scanL))

    0 forward : (slot : Nat) -> Elem slot (map (renameForward (literalSiteMap sites) . nativeEventSite) eventsL) -> Elem slot (map nativeEventSite eventsR)
    forward slot member = case retainElement (renameForward (literalSiteMap sites) . nativeEventSite) eventsL member of
      (row ** (found, sourceAt)) => case siteBirthRow scanL scanR capR noCloseR (renameForward (literalSiteMap sites)) (locatedPeer sites) row found of
        (peer ** (target, _, _, _, mapped)) => replace {p = \n => Elem n (map nativeEventSite eventsR)}
          (trans (sym (cong generationBirthOrdinal mapped)) (trans (moveReadsOrdinal (renameForward (literalSiteMap sites)) (eventChildGeneration row)) sourceAt))
          (elemMap {xs = eventsR} nativeEventSite target)

    0 backward : (slot : Nat) -> Elem slot (map nativeEventSite eventsR) -> Elem slot (map (renameForward (literalSiteMap sites) . nativeEventSite) eventsL)
    backward slot member = case retainElement nativeEventSite eventsR member of
      (row ** (found, sourceAt)) => case siteBirthRow scanR scanL capL noCloseL (renameBackward (literalSiteMap sites)) (locatedPeerBack sites) row found of
        (peer ** (target, _, _, _, mapped)) => replace {p = \n => Elem n (map (renameForward (literalSiteMap sites) . nativeEventSite) eventsL)}
          (trans (cong (renameForward (literalSiteMap sites)) (trans (sym (cong generationBirthOrdinal mapped))
             (moveReadsOrdinal (renameBackward (literalSiteMap sites)) (eventChildGeneration row))))
             (trans (renameRightInverse (literalSiteMap sites) (nativeEventSite row)) sourceAt))
          (elemMap {xs = eventsL} (renameForward (literalSiteMap sites) . nativeEventSite) target)

||| Only the parent-local position law is additional to literal site
||| matching. It is read on native retained scan events with their actual
||| coupled birth stamps, not on all permutations of the common word.
public export
0 CandidateRegistrationPositions :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationGenerationBijection name -> List (RegistrationEvent name key world error value) ->
    List (RegistrationEvent name key world error value) -> Type
CandidateRegistrationPositions mapping left right =
  (eventL, eventR : RegistrationEvent name key world error value) -> Elem eventL left -> Elem eventR right ->
  generationForward mapping (eventChildGeneration eventL) = eventChildGeneration eventR ->
  eventChildPosition eventL = eventChildPosition eventR

||| Rebuild full retained registration correspondence from the literal
||| slot permutation. Components, native activation and parent generations
||| are all read back at their real sites. The only order law is local to
||| the registering actor (Thm. 73(2), lines 2359–2363).
export
0 candidateRegistrationTreeFromSites :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {indexL, indexR : RegistrationIndexState name} -> {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  (sites : LiteralSiteReplay left right) -> UniqueRawNameInsertions name key world error value ne ke right ->
  (capL : ReplayInvariantBundle name key world error value protocol ne ke left) ->
  (capR : ReplayInvariantBundle name key world error value protocol ne ke right) ->
  NoClosingEpisodes name key world error value ne ke left -> NoClosingEpisodes name key world error value ne ke right ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left indexL eventsL -> O20NativeActivationScan ne 0 emptyRegistrationIndex right indexR eventsR ->
  CandidateRegistrationPositions (generationThroughSites (literalSiteMap sites)) eventsL eventsR ->
  (tree : RegistrationCorrespondenceByGeneration ne (generationThroughSites (literalSiteMap sites)) left right **
    (leftFinalIndex tree = indexL, rightFinalIndex tree = indexR))
candidateRegistrationTreeFromSites {name} {key} {world} {error} {value} {eventsL} {eventsR}
    sites uniqueR capL capR noCloseL noCloseR scanL scanR local =
  candidateRegistrationTree scanL scanR (countSiteBirths sites capL capR noCloseL noCloseR scanL scanR) cover
  where
    0 cover : (event : RegistrationEvent name key world error value) -> Elem event eventsR ->
      (peer : RegistrationEvent name key world error value ** (Elem peer eventsL,
        RegistrationEventMatch (generationThroughSites (literalSiteMap sites)) peer event))
    cover event inRight = case siteBirthRow scanR scanL capL noCloseL (renameBackward (literalSiteMap sites)) (locatedPeerBack sites) event inRight of
      (peer ** (inLeft, _, parent, component, backwards)) => case eventParentBorn (replayAligned capL) scanL peer inLeft of
        (markerL ** (exactL, parentBirthL)) => case eventParentBorn (replayAligned capR) scanR event inRight of
          (markerR ** (exactR, parentBirthR)) => (peer ** (inLeft, MkRegistrationEventMatch
            component markerL markerR exactL exactR (forwardStamp event peer backwards)
            (parentStampAtSites sites uniqueR parent parentBirthL parentBirthR)
            (local peer event inLeft inRight (forwardStamp event peer backwards))))
      where
        0 forwardStamp : (a, b : RegistrationEvent name key world error value) ->
          generationBackward (generationThroughSites (literalSiteMap sites)) (eventChildGeneration a) = eventChildGeneration b ->
          generationForward (generationThroughSites (literalSiteMap sites)) (eventChildGeneration b) = eventChildGeneration a
        forwardStamp a b backwards = trans
          (cong (generationForward (generationThroughSites (literalSiteMap sites))) (sym backwards))
          (generationRightInverse (generationThroughSites (literalSiteMap sites)) (eventChildGeneration a))

private
0 markerSpanNoUnload :
  {name, key, world, error : Type} -> {value : key -> Type} -> {parent : name} ->
  {opened, current, end : SystemState name key value world error} ->
  {start : Transitions opened end} -> {rest : Transitions current end} ->
  L3R22ParentSpan parent start rest -> NoParentUnload parent rest -> NoParentUnload parent start
markerSpanNoUnload (L3R22SpanEmpty _) quiet = quiet
markerSpanNoUnload (L3R22SpanExtend edge rest clear gap) quiet =
  markerSpanNoUnload gap (NoParentUnloadStep edge rest (\shape => clear
    (replace {p = L3R22ParentBoundary _} (sym shape) L3R22BoundaryUnload)) quiet)

private
0 birthNotUnload : {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, cut : SystemState name key value world error} -> (edge : Transition start cut) ->
  (child, parent : name) -> (component : Component key value world error) ->
  transitionAction edge = OInsert child (ChildOf parent) component -> transitionAction edge = LUnload parent -> Void
birthNotUnload edge child parent component born unloaded = case trans (sym born) unloaded of Refl impossible

private
0 eventBeginAt :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  AlignedTransitions name key world error value ne ke tape -> O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (marker : RegistrationActivation name ** (eventParentActivation event = Just marker,
    (opening : LocatedActionOccurrence (LBegin (eventParent event)) tape ** (activationBeginOrdinal marker = locatedActionOrdinal opening, NoParentUnload (eventParent event) (afterActionOccurrence opening)))))
eventBeginAt aligned scan event member = case l3r22SurvivingBegin aligned scan event member of
  (cut ** opened) => case l3r22ReadLivePrefix (markerPrefix opened) of
    (prior ** (split, site, _)) => (survivingActivation (retainedAtCut cut) **
      (survivingActivationPresent (retainedAtCut cut),
       (MkLocatedActionOccurrence _ _ prior (markerEdge opened) (markerTail opened) (markerAction opened) split **
         (sym site, markerSpanNoUnload (markerGap opened) (NoParentUnloadStep (birthEdge cut) (postBirthTape cut)
           (birthNotUnload (birthEdge cut) (eventChild event) (eventParent event) (eventComponent event) (birthAction cut))
           (survivingParentEpisodeOpen (retainedAtCut cut)))))))

||| Retained events of the same raw parent in an empty-origin native
||| tape share the very same activation key, with the physical Begin and
||| parent-birth ordinals both fixed by their actual occurrences.
export
0 retainedRowsSameActivation :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  AlignedTransitions name key world error value ne ke tape -> UniqueRawNameInsertions name key world error value ne ke tape ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events ->
  eventParent x = eventParent y -> eventParentActivation x = eventParentActivation y
retainedRowsSameActivation {name} {key} {world} {error} {value} {tape} aligned unique scanned x y atX atY owner =
  case eventParentBorn aligned scanned x atX of
    (activationX ** (presentX, parentX)) => case eventParentBorn aligned scanned y atY of
      (activationY ** (presentY, parentY)) =>
        trans presentX (trans (cong Just (joinParts activationX activationY (sameBirth activationX activationY parentX parentY)
          (sameBegin activationX activationY presentX presentY))) (sym presentY))
  where
    0 joinParts : (a, b : RegistrationActivation name) -> activationParentGeneration a = activationParentGeneration b ->
      activationBeginOrdinal a = activationBeginOrdinal b -> a = b
    joinParts (MkRegistrationActivation parent at) (MkRegistrationActivation _ _) Refl Refl = Refl

    0 sameBirth : (a, b : RegistrationActivation name) ->
      CurrentGenerationBirth name key world error value tape (eventParent x) (activationParentGeneration a) ->
      CurrentGenerationBirth name key world error value tape (eventParent y) (activationParentGeneration b) ->
      activationParentGeneration a = activationParentGeneration b
    sameBirth a b first second = sameAtOwner (eventParent x) (eventParent y) owner first second
      where
        0 sameAtOwner : (p, q : name) -> p = q ->
          CurrentGenerationBirth name key world error value tape p (activationParentGeneration a) ->
          CurrentGenerationBirth name key world error value tape q (activationParentGeneration b) ->
          activationParentGeneration a = activationParentGeneration b
        sameAtOwner p p Refl l r = trans (currentBirthStampExact l)
          (trans (cong (MkRegistrationGeneration p) (uniqueInsertionPosition unique p (currentBirthParent l) (currentBirthParent r)
            (currentBirthComponent l) (currentBirthComponent r) (currentLocatedBirth l) (currentLocatedBirth r)))
            (sym (currentBirthStampExact r)))

    0 sameBegin : (a, b : RegistrationActivation name) -> eventParentActivation x = Just a -> eventParentActivation y = Just b ->
      activationBeginOrdinal a = activationBeginOrdinal b
    sameBegin a b foundL foundR = case eventBeginAt aligned scanned x atX of
      (openedX ** (exactL, (first ** (atFirst, openL)))) => case eventBeginAt aligned scanned y atY of
        (openedY ** (exactR, (second ** (atSecond, openR)))) =>
          trans (cong activationBeginOrdinal (justInjective (trans (sym foundL) exactL)))
            (trans atFirst (trans (sameAtOwner (eventParent x) (eventParent y) owner first second openL openR)
              (trans (sym atSecond) (cong activationBeginOrdinal (justInjective (trans (sym exactR) foundR))))))
      where
        0 sameAtOwner : (p, q : name) -> p = q ->
          (l : LocatedActionOccurrence (LBegin p) tape) -> (r : LocatedActionOccurrence (LBegin q) tape) ->
          NoParentUnload p (afterActionOccurrence l) -> NoParentUnload q (afterActionOccurrence r) ->
          locatedActionOrdinal l = locatedActionOrdinal r
        sameAtOwner p p Refl l r openL openR = survivingBeginsUnique aligned l r openL openR

||| Closing-free specialization of the retained native activation law.
export
0 candidateRowsSameActivation :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (cap : ReplayInvariantBundle name key world error value protocol ne ke tape) ->
  NoClosingEpisodes name key world error value ne ke tape -> UniqueRawNameInsertions name key world error value ne ke tape ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events ->
  eventParent x = eventParent y -> eventParentActivation x = eventParentActivation y
candidateRowsSameActivation cap _ unique scanned = retainedRowsSameActivation (replayAligned cap) unique scanned

||| The counter key in an authenticated retained row reads the registering
||| parent's actual raw name at its physical parent-birth stamp.
export
0 candidateEventActivation :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  AlignedTransitions name key world error value ne ke tape -> O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (marker : RegistrationActivation name ** (eventParentActivation event = Just marker,
    generationName (activationParentGeneration marker) = eventParent event))
candidateEventActivation aligned scanned event member = case eventParentBorn aligned scanned event member of
  (marker ** (found, parent)) => (marker ** (found, cong generationName (currentBirthStampExact parent)))
