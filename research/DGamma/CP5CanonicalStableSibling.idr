module DGamma.CP5CanonicalStableSibling

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5CanonicalInputRoster
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableScope
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22ParentBoundary
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22ParentSpan
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingBegin
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.CP5O20ActivationPositionStepSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5O20WholeClosingJoinSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

private
data NoOwnerBegin : {name, key, world, error : Type} -> {value : key -> Type} -> (owner : name) ->
  {initial, final : SystemState name key value world error} -> Transitions initial final -> Type where
  EndNoBegin : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    {initial : SystemState name key value world error} -> NoOwnerBegin owner (NoTransitions {state = initial})
  StepNoBegin : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    {initial, middle, final : SystemState name key value world error} -> {edge : Transition initial middle} ->
    {later : Transitions middle final} -> Not (transitionAction edge = LBegin owner) ->
    NoOwnerBegin owner later -> NoOwnerBegin owner (MoreTransitions edge later)

private
0 installedNoOwnerBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  InstalledTrace name key world error value ne ke owner trace -> NoOwnerBegin owner trace
installedNoOwnerBegin ne ke owner (InstalledEnd _) = EndNoBegin
installedNoOwnerBegin {name} {key} {world} {error} {value} ne ke owner {first}
    (InstalledStep {middle} action tag checked tape already later) = StepNoBegin rejects (installedNoOwnerBegin ne ke owner later)
  where
    0 rejects : Not (action = LBegin owner)
    rejects same = absurd (trans (sym already) (fst (snd (lBeginBoundary ne ke owner first middle tag
      (replace {p = \a => checkedApplyAction @{ne} @{ke} a first = Just (tag, middle)} same checked)))))

private
0 noBeginAcrossParentSpan : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
  {opened, current, end : SystemState name key value world error} -> {fromMarker : Transitions opened end} -> {tail : Transitions current end} ->
  L3R22ParentSpan owner fromMarker tail -> NoOwnerBegin owner tail -> NoOwnerBegin owner fromMarker
noBeginAcrossParentSpan (L3R22SpanEmpty _) quiet = quiet
noBeginAcrossParentSpan (L3R22SpanExtend edge rest clear gap) quiet =
  noBeginAcrossParentSpan gap (StepNoBegin (\isBegin => clear
    (replace {p = L3R22ParentBoundary _} (sym isBegin) L3R22BoundaryBegin)) quiet)

export
0 retainedPostBirthInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  AlignedTransitions name key world error value ne ke trace -> RegistrationDiscipline protocol ne trace ->
  {event : RegistrationEvent name key world error value} ->
  (cut : L3R22RetainedCut ne trace event) -> InstalledTrace name key world error value ne ke (eventParent event) (MoreTransitions (birthEdge cut) (postBirthTape cut))
retainedPostBirthInstalled {name} {key} {world} {error} {value} ne ke protocol aligned discipline {event} cut =
  case l3r22ReadLivePrefix (retainedPrefix cut) of
    (prior ** (split, _, _)) => o19InstalledNoUnloadTrace ne ke (eventParent event) (MoreTransitions (birthEdge cut) (postBirthTape cut))
        (snd (alignedAppendSplit prior (MoreTransitions (birthEdge cut) (postBirthTape cut))
          (replace {p = AlignedTransitions name key world error value ne ke} (sym split) aligned)))
        (NoParentUnloadStep (birthEdge cut) (postBirthTape cut) (notUnload (birthAction cut))
          (survivingParentEpisodeOpen (retainedAtCut cut)))
        (o20ParentInstalledAtRegistrationCut name key world error value protocol ne prior (birthEdge cut) (postBirthTape cut)
          (eventChild event) (eventParent event) (eventComponent event) (birthAction cut)
          (replace {p = RegistrationDiscipline protocol ne} (sym split) discipline))
  where
    0 notUnload : {action : Action name key value world error} ->
      action = OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event) -> Not (action = LUnload (eventParent event))
    notUnload Refl Refl impossible

private
0 retainedPostBirthNoBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  AlignedTransitions name key world error value ne ke trace -> RegistrationDiscipline protocol ne trace ->
  {event : RegistrationEvent name key world error value} ->
  (cut : L3R22RetainedCut ne trace event) -> NoOwnerBegin (eventParent event) (MoreTransitions (birthEdge cut) (postBirthTape cut))
retainedPostBirthNoBegin ne ke protocol aligned discipline {event} cut = installedNoOwnerBegin ne ke (eventParent event)
  (retainedPostBirthInstalled ne ke protocol aligned discipline cut)

private
0 ownBeginAt : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (owner : name) -> (action : Action name key value world error) -> Dec (action = LBegin owner)
ownBeginAt ne owner (OInsert _ _ _) = No (\Refl impossible)
ownBeginAt ne owner (ORetire _) = No (\Refl impossible)
ownBeginAt ne owner (ORemove _) = No (\Refl impossible)
ownBeginAt ne owner (LBegin acting) with (decEq @{ne} acting owner)
  ownBeginAt ne owner (LBegin owner) | Yes Refl = Yes Refl
  ownBeginAt ne owner (LBegin acting) | No distinct = No (\Refl => distinct Refl)
ownBeginAt ne owner (LAdvance _) = No (\Refl impossible)
ownBeginAt ne owner (LDivert _) = No (\Refl impossible)
ownBeginAt ne owner (LLeave _) = No (\Refl impossible)
ownBeginAt ne owner (LUnload _) = No (\Refl impossible)

private
0 beginSite : {p : Type} -> Nat -> Dec p -> Maybe Nat
beginSite site (Yes _) = Just site
beginSite _ (No _) = Nothing

public export
0 lastOwnerBegin : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (owner : name) ->
  {initial, final : SystemState name key value world error} -> Nat -> Transitions initial final -> Maybe Nat
lastOwnerBegin ne owner site NoTransitions = Nothing
lastOwnerBegin ne owner site (MoreTransitions edge later) = case lastOwnerBegin ne owner (S site) later of
  Just found => Just found
  Nothing => beginSite site (ownBeginAt ne owner (transitionAction edge))

private
0 noLastBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (owner : name) -> {initial, final : SystemState name key value world error} ->
  (site : Nat) -> (trace : Transitions initial final) -> NoOwnerBegin owner trace -> lastOwnerBegin ne owner site trace = Nothing
noLastBegin ne owner site NoTransitions EndNoBegin = Refl
noLastBegin ne owner site (MoreTransitions edge rest) (StepNoBegin absent later) = rewrite noLastBegin ne owner (S site) rest later in
  end (ownBeginAt ne owner (transitionAction edge))
  where
    0 end : (seen : Dec (transitionAction edge = LBegin owner)) -> beginSite site seen = Nothing
    end (Yes exact) = void (absent exact)
    end (No _) = Refl

private
0 lastOwnerBeginAtCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (owner : name) -> {initial, before, afterState, final : SystemState name key value world error} ->
  (site : Nat) -> (prior : Transitions initial before) -> (edge : Transition before afterState) -> (later : Transitions afterState final) ->
  transitionAction edge = LBegin owner -> NoOwnerBegin owner later ->
  lastOwnerBegin ne owner site (appendTransitions prior (MoreTransitions edge later)) = Just (site + transitionCount prior)
lastOwnerBeginAtCut ne owner site NoTransitions edge later label safe = rewrite noLastBegin ne owner (S site) later safe in
  rewrite plusZeroRightNeutral site in choose (ownBeginAt ne owner (transitionAction edge))
  where
    0 choose : (seen : Dec (transitionAction edge = LBegin owner)) -> beginSite site seen = Just site
    choose (Yes _) = Refl
    choose (No notBegin) = void (notBegin label)
lastOwnerBeginAtCut ne owner site (MoreTransitions current prior) edge later label safe =
  rewrite lastOwnerBeginAtCut ne owner (S site) prior edge later label safe in
    cong Just (plusSuccRightSucc site (transitionCount prior))

||| Every retained row names the very last native Begin of its parent.
||| Earlier activations cannot alias sibling positions: after the retained
||| child the parent is installed, and a checked Begin would need an unload.
export
0 retainedAtLastOwnerBegin : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  AlignedTransitions name key world error value ne ke trace -> RegistrationDiscipline protocol ne trace ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (activation : RegistrationActivation name **
    (eventParentActivation event = Just activation,
     lastOwnerBegin ne (eventParent event) 0 trace = Just (activationBeginOrdinal activation)))
retainedAtLastOwnerBegin ne ke protocol trace aligned discipline scan event member =
  case l3r22SurvivingBegin aligned scan event member of
    (cut ** opened) => case l3r22ReadLivePrefix (markerPrefix opened) of
      (prior ** (split, count, _)) => (survivingActivation (retainedAtCut cut) **
        (survivingActivationPresent (retainedAtCut cut), trans (cong (lastOwnerBegin ne (eventParent event) 0) (sym split))
          (trans (lastOwnerBeginAtCut ne (eventParent event) 0 prior (markerEdge opened) (markerTail opened) (markerAction opened)
            (noBeginAcrossParentSpan (markerGap opened) (retainedPostBirthNoBegin ne ke protocol aligned discipline cut)))
            (cong Just count))))

private
0 counterMonotone : {name : Type} -> (ne : DecEq name) -> (read, updated : RegistrationActivation name) ->
  (counts : List (RegistrationActivation name, Nat)) ->
  LTE (childrenBornInActivation @{ne} read counts)
      (childrenBornInActivation @{ne} read (incrementChildrenBornInActivation @{ne} updated counts))
counterMonotone ne read updated [] = LTEZero
counterMonotone ne read updated ((candidate, count) :: rest) with (sameRegistrationActivation @{ne} updated candidate)
  counterMonotone ne read updated ((candidate, count) :: rest) | True with (sameRegistrationActivation @{ne} read candidate) proof readNow
    counterMonotone ne read updated ((candidate, count) :: rest) | True | True = lteSuccRight reflexive
    counterMonotone ne read updated ((candidate, count) :: rest) | True | False = reflexive
  counterMonotone ne read updated ((candidate, count) :: rest) | False with (sameRegistrationActivation @{ne} read candidate) proof readNow
    counterMonotone ne read updated ((candidate, count) :: rest) | False | True = reflexive
    counterMonotone ne read updated ((candidate, count) :: rest) | False | False = counterMonotone ne read updated rest

private
0 countBeforeEvent : {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (activation : RegistrationActivation name) -> (events : List (RegistrationEvent name key world error value)) ->
  (counts : List (RegistrationActivation name, Nat)) -> o20ChronologicalPositions ne events counts ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> eventParentActivation event = Just activation ->
  LTE (childrenBornInActivation @{ne} activation counts) (eventChildPosition event)
countBeforeEvent ne activation [] counts scan event none chosen = void (uninhabited none)
countBeforeEvent ne activation (MkRegistrationEvent _ _ _ _ Nothing _ :: rest) counts scan _ Here Refl impossible
countBeforeEvent ne activation (MkRegistrationEvent _ _ _ _ Nothing _ :: rest) counts (_, later) event (There member) chosen =
  countBeforeEvent ne activation rest counts later event member chosen
countBeforeEvent ne activation (MkRegistrationEvent _ _ _ _ (Just earlier) _ :: rest) counts (headPosition, later) _ Here chosen =
  replace {p = \at => LTE (childrenBornInActivation @{ne} activation counts) at}
    (trans (cong (\keyAt => childrenBornInActivation @{ne} keyAt counts) (sym (justInjective chosen))) (sym headPosition)) reflexive
countBeforeEvent ne activation (MkRegistrationEvent _ _ _ _ (Just earlier) _ :: rest) counts (_, later) event (There member) chosen =
  transitive (counterMonotone ne activation earlier counts)
    (countBeforeEvent ne activation rest (incrementChildrenBornInActivation @{ne} earlier counts) later event member chosen)

private
0 positionsPinEventInActivation : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (events : List (RegistrationEvent name key world error value)) ->
  (counts : List (RegistrationActivation name, Nat)) -> o20ChronologicalPositions ne events counts ->
  (x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events ->
  (activation : RegistrationActivation name) -> eventParentActivation x = Just activation -> eventParentActivation y = Just activation ->
  eventChildPosition x = eventChildPosition y -> x = y
positionsPinEventInActivation ne [] counts scan x y none _ a atX atY same = void (uninhabited none)
positionsPinEventInActivation ne (MkRegistrationEvent _ _ _ _ Nothing _ :: rest) counts (_, later) x y px py a atX atY same =
  case px of
    Here => void (nothingIsNotJust atX)
    There ix => case py of
      Here => void (nothingIsNotJust atY)
      There iy => positionsPinEventInActivation ne rest counts later x y ix iy a atX atY same
positionsPinEventInActivation ne (MkRegistrationEvent _ _ _ _ (Just earlier) position :: rest) counts (headPosition, later) x y px py a atX atY same =
  case px of
    Here => case py of
      Here => Refl
      There iy => void (succNotLTEpred (replace {p = \below => LTE below (childrenBornInActivation @{ne} earlier counts)}
        (o20IncrementActivationCount ne earlier counts)
        (replace {p = LTE (childrenBornInActivation @{ne} earlier (incrementChildrenBornInActivation @{ne} earlier counts))}
          (trans (sym same) headPosition)
          (countBeforeEvent ne earlier rest (incrementChildrenBornInActivation @{ne} earlier counts) later y iy (trans atY (sym atX))))))
    There ix => case py of
      Here => void (succNotLTEpred (replace {p = \below => LTE below (childrenBornInActivation @{ne} earlier counts)}
        (o20IncrementActivationCount ne earlier counts)
        (replace {p = LTE (childrenBornInActivation @{ne} earlier (incrementChildrenBornInActivation @{ne} earlier counts))}
          (trans same headPosition)
          (countBeforeEvent ne earlier rest (incrementChildrenBornInActivation @{ne} earlier counts) later x ix (trans atX (sym atY))))))
      There iy => positionsPinEventInActivation ne rest (incrementChildrenBornInActivation @{ne} earlier counts) later x y ix iy a atX atY same

private
0 readLinkEvent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq (RegistrationGeneration name)) -> (events : List (RegistrationEvent name key world error value)) ->
  (stamp, parent : RegistrationGeneration name) -> (slot : Nat) -> retainedLink eq stamp events = Just (parent, slot) ->
  (event : RegistrationEvent name key world error value **
    (Elem event events, eventChildGeneration event = stamp, registrationLink event = Just (parent, slot)))
readLinkEvent eq events stamp parent slot exact with (retainedEventAt eq stamp events) proof chosen
  readLinkEvent eq events stamp parent slot Refl | Nothing impossible
  readLinkEvent eq events stamp parent slot exact | Just event = case retainedEventFound eq stamp events chosen of
    (listed, same) => (event ** (listed, same, exact))

private
0 equalActivations : {name : Type} -> (x, y : RegistrationActivation name) ->
  activationParentGeneration x = activationParentGeneration y -> activationBeginOrdinal x = activationBeginOrdinal y -> x = y
equalActivations (MkRegistrationActivation _ _) (MkRegistrationActivation _ _) parent opened = cong2 MkRegistrationActivation parent opened

||| Addresses need not distinguish activations by a physical opening
||| ordinal: retained siblings of the same parent generation all come from
||| its one real surviving Begin, and that activation increments its slot
||| counter exactly once per retained registration.
export
0 nativeSiblingLinkInjective : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  AlignedTransitions name key world error value ne ke trace -> RegistrationDiscipline protocol ne trace ->
  {index : RegistrationIndexState name} -> (events : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  (eq : DecEq (RegistrationGeneration name)) -> (a, b, parent : RegistrationGeneration name) -> (slot : Nat) ->
  retainedLink eq a events = Just (parent, slot) -> retainedLink eq b events = Just (parent, slot) -> a = b
nativeSiblingLinkInjective {name} {key} {world} {error} {value} ne ke protocol trace aligned discipline {index} events scan eq a b parent slot seenA seenB =
  case readLinkEvent eq events a parent slot seenA of
    (left ** (atL, stampL, linkL)) => case readLinkEvent eq events b parent slot seenB of
      (right ** (atR, stampR, linkR)) => trans (sym stampL) (trans (cong eventChildGeneration (join left right atL atR linkL linkR)) stampR)
  where
    0 ownerOf : (event : RegistrationEvent name key world error value) -> Elem event events ->
      registrationLink event = Just (parent, slot) -> generationName parent = eventParent event
    ownerOf event listed exact = case nativeParentBeforeRetained ne ke trace aligned scan event listed of
      (stamp ** (link, native, _)) => trans
        (cong (generationName . fst) (justInjective (trans (sym exact) link)))
        (cong generationName (currentBirthStampExact native))

    0 join : (x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events ->
      registrationLink x = Just (parent, slot) -> registrationLink y = Just (parent, slot) -> x = y
    join x y px py xLink yLink = case retainedAtLastOwnerBegin ne ke protocol trace aligned discipline scan x px of
      (actX ** (atX, lastX)) => case retainedAtLastOwnerBegin ne ke protocol trace aligned discipline scan y py of
        (actY ** (atY, lastY)) => use actX actY atX atY (justInjective
          (trans (sym lastX) (trans (cong (\owner => lastOwnerBegin ne owner 0 trace)
            (trans (sym (ownerOf x px xLink)) (ownerOf y py yLink))) lastY)))
      where
        0 use : (actX, actY : RegistrationActivation name) -> eventParentActivation x = Just actX -> eventParentActivation y = Just actY ->
          activationBeginOrdinal actX = activationBeginOrdinal actY -> x = y
        use actX actY atX atY sameOpen = positionsPinEventInActivation ne events []
          (o20NativeChronologicalPositions ne 0 emptyRegistrationIndex trace index events scan)
          x y px py actX atX (trans atY (cong Just (sym (equalActivations actX actY
            (cong fst (trans leftKey (sym rightKey))) sameOpen)))) (cong snd (trans leftKey (sym rightKey)))
          where
            0 leftKey : (activationParentGeneration actX, eventChildPosition x) = (parent, slot)
            leftKey = justInjective (trans (sym (cong (map (\a => (activationParentGeneration a, eventChildPosition x))) atX)) xLink)

            0 rightKey : (activationParentGeneration actY, eventChildPosition y) = (parent, slot)
            rightKey = justInjective (trans (sym (cong (map (\a => (activationParentGeneration a, eventChildPosition y))) atY)) yLink)

||| Numerical physical fuel bounds the proof recursion, not the result.
||| Every genuine retained key computes at that fuel; no two such keys
||| share an address, including historical generations removed at the end.
export
0 nativeAddressInjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  {index : RegistrationIndexState name} -> (events : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  (premises : CanonicalizationPremises name key world error value protocol ne ke trace) ->
  UniqueRawNameInsertions name key world error value ne ke trace ->
  ClosingFreeReduction name key world error value protocol ne ke trace ->
  (eq : DecEq (RegistrationGeneration name)) -> (x, y : RegistrationGeneration name) ->
  RetainedBirthDomain trace events x -> RetainedBirthDomain trace events y ->
  (stableBirthAddress (\s => rootAnchorIndex eq s (rootBirthAnchors 0 trace)) (\s => retainedLink eq s events) (transitionCount trace) x =
   stableBirthAddress (\s => rootAnchorIndex eq s (rootBirthAnchors 0 trace)) (\s => retainedLink eq s events) (transitionCount trace) y) ->
  x = y
nativeAddressInjection ne ke protocol trace events scan premises unique reduction eq x y domainX domainY same =
  case nativeBirthRooted ne ke protocol trace scan premises unique reduction eq x domainX of
    (addrX ** rootX) => case nativeBirthRooted ne ke protocol trace scan premises unique reduction eq y domainY of
      (addrY ** rootY) => rootedBirthAddressInjective (rootIndexInjective eq (rootBirthAnchors 0 trace))
        (nativeSiblingLinkInjective ne ke protocol trace (replayAligned (chainReplayCapital premises))
          (replayDiscipline (chainReplayCapital premises)) events scan eq)
        rootX (replace {p = RootedBirth (\s => rootAnchorIndex eq s (rootBirthAnchors 0 trace)) (\s => retainedLink eq s events) y}
          (sym (justInjective (trans (sym (rootedBirthReadsBack (transitionCount trace)
            (lteSuccLeft (nativeDomainOrdinalBound trace scan x domainX)) rootX))
            (trans same (rootedBirthReadsBack (transitionCount trace)
              (lteSuccLeft (nativeDomainOrdinalBound trace scan y domainY)) rootY))))) rootY)

private
0 chronologicalBirthOrdinals : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ordinal : Nat} -> {first, final : SystemState name key value world error} -> {trace : Transitions first final} ->
  {index, finalIndex : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne ordinal index trace finalIndex events -> ByOrdinal (generationBirthOrdinal . eventChildGeneration) ordinal events
chronologicalBirthOrdinals O20ActivationScanEnd = NoOrdinals
chronologicalBirthOrdinals (O20ActivationScanOrdinary _ _ _ _ _ rest) = weakenFloor (lteSuccRight reflexive) (chronologicalBirthOrdinals rest)
chronologicalBirthOrdinals (O20ActivationScanDeleted _ _ _ _ rest) = weakenFloor (lteSuccRight reflexive) (chronologicalBirthOrdinals rest)
chronologicalBirthOrdinals {index = MkRegistrationIndexState _ _ _ _} (O20ActivationScanRetained _ _ _ _ rest) =
  NextOrdinal reflexive (chronologicalBirthOrdinals rest)

private
0 chronologicalBirthPositions : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (events : List (RegistrationEvent name key world error value)) -> (counts : List (RegistrationActivation name, Nat)) ->
  {floor : Nat} -> ByOrdinal (generationBirthOrdinal . eventChildGeneration) floor events -> o20ChronologicalPositions ne events counts ->
  (x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events ->
  (activation : RegistrationActivation name) -> eventParentActivation x = Just activation -> eventParentActivation y = Just activation ->
  LT (generationBirthOrdinal (eventChildGeneration x)) (generationBirthOrdinal (eventChildGeneration y)) -> LT (eventChildPosition x) (eventChildPosition y)
chronologicalBirthPositions ne [] counts NoOrdinals trace x y none _ a atX atY earlier = void (uninhabited none)
chronologicalBirthPositions ne (MkRegistrationEvent _ _ _ _ Nothing _ :: rest) counts (NextOrdinal _ ords) counters x y px py a atX atY earlier =
  case px of
    Here => void (nothingIsNotJust atX)
    There ix => case py of
      Here => void (nothingIsNotJust atY)
      There iy => chronologicalBirthPositions ne rest counts ords (snd counters) x y ix iy a atX atY earlier
chronologicalBirthPositions ne (MkRegistrationEvent _ _ _ _ (Just before) position :: rest) counts (NextOrdinal _ ords) counters x y px py a atX atY earlier =
  case px of
    Here => case py of
      Here => void (succNotLTEpred earlier)
      There iy => replace {p = \low => LTE low (eventChildPosition y)} (trans (o20IncrementActivationCount ne before counts) (cong S (sym (fst counters))))
        (countBeforeEvent ne before rest (incrementChildrenBornInActivation @{ne} before counts) (snd counters) y iy (trans atY (sym atX)))
    There ix => case py of
      Here => void (succNotLTEpred (transitive earlier (lteSuccLeft (ordinalBound ords ix))))
      There iy => chronologicalBirthPositions ne rest (incrementChildrenBornInActivation @{ne} before counts) ords (snd counters) x y ix iy a atX atY earlier

||| The old native chronology graph's sibling edge is exactly semantic
||| parent-local slot order, even while physical birth ordinals differ.
export
0 nativeSiblingOrderIsLogical : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  AlignedTransitions name key world error value ne ke trace -> RegistrationDiscipline protocol ne trace ->
  {index : RegistrationIndexState name} -> (events : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  UniqueRawNameInsertions name key world error value ne ke trace ->
  (x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events -> eventParent x = eventParent y ->
  (LT (generationBirthOrdinal (eventChildGeneration x)) (generationBirthOrdinal (eventChildGeneration y)) -> LT (eventChildPosition x) (eventChildPosition y),
   LT (eventChildPosition x) (eventChildPosition y) -> LT (generationBirthOrdinal (eventChildGeneration x)) (generationBirthOrdinal (eventChildGeneration y)))
nativeSiblingOrderIsLogical {name} {key} {world} {error} {value} ne ke protocol trace aligned discipline {index} events scan unique x y px py sameParent =
  case retainedAtLastOwnerBegin ne ke protocol trace aligned discipline scan x px of
    (actX ** (atX, lastX)) => case retainedAtLastOwnerBegin ne ke protocol trace aligned discipline scan y py of
      (actY ** (atY, lastY)) =>
        let 0 sameAct = equalActivations actX actY (shareParentStamp actX atX actY atY) (justInjective
              (trans (sym lastX) (trans (cong (\owner => lastOwnerBegin ne owner 0 trace) sameParent) lastY))) in
          (physicalToLogical x y px py actX atX (trans atY (cong Just (sym sameAct))),
           logicalToPhysical actX atX (trans atY (cong Just (sym sameAct))))
  where
    0 posRead : o20ChronologicalPositions ne events []
    posRead = o20NativeChronologicalPositions ne 0 emptyRegistrationIndex trace index events scan

    0 ordRead : ByOrdinal (generationBirthOrdinal . eventChildGeneration) 0 events
    ordRead = chronologicalBirthOrdinals scan

    0 physicalToLogical : (a, b : RegistrationEvent name key world error value) -> Elem a events -> Elem b events ->
      (act : RegistrationActivation name) -> eventParentActivation a = Just act -> eventParentActivation b = Just act ->
      LT (generationBirthOrdinal (eventChildGeneration a)) (generationBirthOrdinal (eventChildGeneration b)) -> LT (eventChildPosition a) (eventChildPosition b)
    physicalToLogical a b pa pb act atA atB = chronologicalBirthPositions ne events [] ordRead posRead a b pa pb act atA atB

    0 logicalToPhysical : (act : RegistrationActivation name) -> eventParentActivation x = Just act -> eventParentActivation y = Just act ->
      LT (eventChildPosition x) (eventChildPosition y) -> LT (generationBirthOrdinal (eventChildGeneration x)) (generationBirthOrdinal (eventChildGeneration y))
    logicalToPhysical act atX atY logical = case isLT (generationBirthOrdinal (eventChildGeneration x)) (generationBirthOrdinal (eventChildGeneration y)) of
      Yes ordered => ordered
      No reversed => case isLT (generationBirthOrdinal (eventChildGeneration y)) (generationBirthOrdinal (eventChildGeneration x)) of
        Yes backward => void (succNotLTEpred (transitive logical (lteSuccLeft (physicalToLogical y x py px act atY atX backward))))
        No neither => void (succNotLTEpred (replace {p = LTE (S (eventChildPosition x))}
          (cong eventChildPosition (sym (ordinalIdentifiesRow ordRead px py
            (antisymmetric (notLTImpliesGTE neither) (notLTImpliesGTE reversed))))) logical))

    0 parentStampAt : (event : RegistrationEvent name key world error value) -> Elem event events ->
      (act : RegistrationActivation name) -> eventParentActivation event = Just act ->
      CurrentGenerationBirth name key world error value trace (eventParent event) (activationParentGeneration act)
    parentStampAt event member act at = case nativeParentBeforeRetained ne ke trace aligned scan event member of
      (stamp ** (link, native, _)) => replace {p = CurrentGenerationBirth name key world error value trace (eventParent event)}
        (sym (cong fst (justInjective (trans (sym (cong (map (\a => (activationParentGeneration a, eventChildPosition event))) at)) link)))) native

    0 shareParentStamp : (actX : RegistrationActivation name) -> eventParentActivation x = Just actX ->
      (actY : RegistrationActivation name) -> eventParentActivation y = Just actY -> activationParentGeneration actX = activationParentGeneration actY
    shareParentStamp actX atX actY atY = exact (parentStampAt x px actX atX) (parentStampAt y py actY atY) sameParent
      where
        0 exact : {a, b : name} -> CurrentGenerationBirth name key world error value trace a (activationParentGeneration actX) ->
          CurrentGenerationBirth name key world error value trace b (activationParentGeneration actY) ->
          a = b -> activationParentGeneration actX = activationParentGeneration actY
        exact {a} (MkCurrentGenerationBirth pl cl birthL stampL) (MkCurrentGenerationBirth pr cr birthR stampR) Refl =
          trans stampL (trans (cong (MkRegistrationGeneration a) (uniqueInsertionPosition unique a pl pr cl cr birthL birthR)) (sym stampR))
