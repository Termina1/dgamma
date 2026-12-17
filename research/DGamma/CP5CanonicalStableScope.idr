module DGamma.CP5CanonicalStableScope

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CanonicalReleaseOrder
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalScopeOrder
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5L3R22ReadLivePrefix
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingBegin
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5R216OriginalRelease
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 retainedAtOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, end : SystemState name key value world error} ->
  {trace : Transitions initial end} -> {event : RegistrationEvent name key world error value} ->
  (cut : L3R22RetainedCut ne trace event) -> generationBirthOrdinal (eventChildGeneration event) = birthOrdinal cut
retainedAtOrdinal (MkL3R22RetainedCut _ (MkRegistrationIndexState _ _ _ _) _ _ _ _ _ _ exact _) =
  cong (generationBirthOrdinal . eventChildGeneration) exact

private
0 locationTransportOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {left, right : Transitions first end} ->
  {a : Action name key value world error} -> (same : left = right) -> (birth : LocatedActionOccurrence a left) ->
  locatedActionOrdinal (replace {p = LocatedActionOccurrence a} same birth) = locatedActionOrdinal birth
locationTransportOrdinal Refl birth = Refl

||| Follow any retained birth's own scanner link to the authenticated parent
||| birth at a strictly earlier native position. No endpoint survival of the
||| child, no rank equality, and no equality of two source ordinals are used.
export
0 nativeParentBeforeRetained : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  (trace : Transitions initial end) -> AlignedTransitions name key world error value ne ke trace ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (stamp : RegistrationGeneration name **
    (registrationLink event = Just (stamp, eventChildPosition event),
     CurrentGenerationBirth name key world error value trace (eventParent event) stamp,
     LT (generationBirthOrdinal stamp) (generationBirthOrdinal (eventChildGeneration event))))
nativeParentBeforeRetained {name} {key} {world} {error} {value} ne ke trace aligned scan event member =
  case l3r22SurvivingBegin aligned scan event member of
    (cut ** opened) => follow cut (activationParentGeneration (survivingActivation (retainedAtCut cut)))
      (cong (map (\a => (activationParentGeneration a, eventChildPosition event))) (survivingActivationPresent (retainedAtCut cut)))
      (stampAtCut opened)
  where
    0 follow : (cut : L3R22RetainedCut ne trace event) -> (stamp : RegistrationGeneration name) ->
      registrationLink event = Just (stamp, eventChildPosition event) ->
      lookupCurrentGeneration @{ne} (eventParent event) (indexedLiveGenerations (birthIndex cut)) = Just stamp ->
      (stamp : RegistrationGeneration name **
        (registrationLink event = Just (stamp, eventChildPosition event),
         CurrentGenerationBirth name key world error value trace (eventParent event) stamp,
         LT (generationBirthOrdinal stamp) (generationBirthOrdinal (eventChildGeneration event))))
    follow cut stamp link live = case l3r22ReadLivePrefix (retainedPrefix cut) of
      (prior ** (split, count, scanned)) => lift cut stamp link prior split count
        (currentBirthFromGenerationScan name key world error value ne prior (birthOrdinal cut)
          (indexedLiveGenerations (birthIndex cut)) scanned (eventParent event) stamp live)
      where
        0 lift : (cut : L3R22RetainedCut ne trace event) -> (stamp : RegistrationGeneration name) ->
          registrationLink event = Just (stamp, eventChildPosition event) ->
          (prior : Transitions initial (beforeBirth cut)) ->
          appendTransitions prior (MoreTransitions (birthEdge cut) (postBirthTape cut)) = trace ->
          transitionCount prior = birthOrdinal cut ->
          CurrentGenerationBirth name key world error value prior (eventParent event) stamp ->
          (stamp : RegistrationGeneration name **
            (registrationLink event = Just (stamp, eventChildPosition event),
             CurrentGenerationBirth name key world error value trace (eventParent event) stamp,
             LT (generationBirthOrdinal stamp) (generationBirthOrdinal (eventChildGeneration event))))
        lift cut stamp link prior split count (MkCurrentGenerationBirth role component hit exact) =
          (stamp ** (link, MkCurrentGenerationBirth role component
            (replace {p = LocatedActionOccurrence (OInsert (eventParent event) role component)} split
              (beforeCutOccurrence name key world error value prior (MoreTransitions (birthEdge cut) (postBirthTape cut))
                (OInsert (eventParent event) role component) hit))
            (trans exact (cong (MkRegistrationGeneration (eventParent event))
              (sym (trans (locationTransportOrdinal split (beforeCutOccurrence name key world error value prior
                (MoreTransitions (birthEdge cut) (postBirthTape cut)) (OInsert (eventParent event) role component) hit))
                (beforeCutOccurrenceOrdinal name key world error value prior (MoreTransitions (birthEdge cut) (postBirthTape cut))
                  (OInsert (eventParent event) role component) hit))))),
            replace {p = \earlier => LT earlier (generationBirthOrdinal (eventChildGeneration event))}
              (cong generationBirthOrdinal (sym exact))
              (replace {p = LT (locatedActionOrdinal hit)} (trans count (sym (retainedAtOrdinal cut)))
                (o19LocatedOrdinalBound hit))))

private
0 seenCheckedEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {action : Action name key value world error} ->
  (location : LocatedActionOccurrence action trace) -> AlignedTransitions name key world error value ne ke trace ->
  checkedApplyAction @{ne} @{ke} action (actionBeforeState location) = Just (transitionTag (locatedTransition location), actionAfterState location)
seenCheckedEdge {name} {key} {world} {error} {value} {ne} {ke} {action}
    (MkLocatedActionOccurrence before afterState prior edge rest exact split) aligned =
  case snd (alignedAppendSplit prior (MoreTransitions edge rest)
      (replace {p = AlignedTransitions name key world error value ne ke} (sym split) aligned)) of
    AlignedStep _ tag checked _ _ => replace {p = \a => checkedApplyAction @{ne} @{ke} a before = Just (tag, afterState)} exact checked

private
0 parentBirthOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {actor : name} -> {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  FirstScopeBirth ne actor trace ->
  (parent : Parent name ** component : Component key value world error ** LocatedActionOccurrence (OInsert actor parent component) trace)
parentBirthOccurrence (ScopeBirthHere step rest absent parent component label) =
  (parent ** component ** MkLocatedActionOccurrence _ _ NoTransitions step rest label Refl)
parentBirthOccurrence (ScopeBirthLater step rest absent later) = case parentBirthOccurrence later of
  (parent ** component ** MkLocatedActionOccurrence before afterState history picked suffix label exact) =>
    (parent ** component ** MkLocatedActionOccurrence before afterState (MoreTransitions step history) picked suffix label
      (cong (MoreTransitions step) exact))

||| A real checked parent-scope use from an empty origin authenticates a
||| parent birth in the same tape. This is used on the actual reduction, so
||| a removed historical birth cannot be used to fake a retained link.
export
0 birthAtScopeUse : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  {trace : Transitions initial end} -> AlignedTransitions name key world error value ne ke trace ->
  bindings (registry initial) = [] -> (actor : name) -> {action : Action name key value world error} ->
  (use : LocatedActionOccurrence action trace) -> RequiresResident actor action ->
  (role : Parent name ** component : Component key value world error **
    LocatedActionOccurrence (OInsert actor role component) trace)
birthAtScopeUse {name} {key} {world} {error} {value} ne ke {initial} aligned empty actor {action} use needs =
  case parentBirthOccurrence (scopeBirthBeforeUse ne ke actor (beforeActionOccurrence use) (alignedBeforePhysicalHit use aligned)
    (lookupFiberEmptyRegistry ne actor initial empty) action (transitionTag (locatedTransition use)) needs (seenCheckedEdge use aligned)) of
    (role ** component ** previous) => (role ** component **
      replace {p = LocatedActionOccurrence (OInsert actor role component)} (actionOccurrenceDecomposition use)
        (beforeCutOccurrence name key world error value (beforeActionOccurrence use)
          (MoreTransitions (locatedTransition use) (afterActionOccurrence use)) (OInsert actor role component) previous))

public export
0 RetainedBirthDomain : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> Transitions initial end ->
  List (RegistrationEvent name key world error value) -> RegistrationGeneration name -> Type
RetainedBirthDomain trace events stamp = Either (Elem stamp (rootBirthAnchors 0 trace)) (Elem stamp (birthStamps events))

||| Every birth that actually survived deletion belongs to the stable input
||| domain in its original namespace, even if subsequently removed.
export
0 reducedBirthInAddressDomain : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (original : Transitions initial end) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex original index events ->
  CanonicalizationPremises name key world error value protocol ne ke original ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  {child : name} -> (role : Parent name) -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert child role component) (reducedTrace reduction)) ->
  RetainedBirthDomain original events (MkRegistrationGeneration child
    (locatedActionOrdinal (replayActionOrigin (reductionOccurrenceCorrespondence reduction) birth)))
reducedBirthInAddressDomain ne ke protocol original scan premises reduction Root birth =
  Left (rootBirthAnchorComplete 0 (replayActionOrigin (reductionOccurrenceCorrespondence reduction) birth))
reducedBirthInAddressDomain {name} {key} {world} {error} {value} ne ke protocol original {events} scan premises reduction
    {child} (ChildOf parent) {component} (MkLocatedActionOccurrence before afterState earlier edge later action split) =
  row (MkLocatedGeneratedRegistration before afterState earlier edge later action split)
  where
    0 row : (pick : LocatedGeneratedRegistration child parent component (reducedTrace reduction)) ->
      RetainedBirthDomain original events (MkRegistrationGeneration child
        (locatedActionOrdinal (replayActionOrigin (reductionOccurrenceCorrespondence reduction) (generatedRegistrationActionOccurrence pick))))
    row pick = case reducedBirthOriginInRetained ne ke protocol original scan premises reduction pick of
      (event ** (inDomain, _, _, _, same)) => Right (replace {p = \stamp => Elem stamp (birthStamps events)}
        (trans same (cong (MkRegistrationGeneration child . locatedActionOrdinal)
          (replayGeneratedActionOriginCoherent (reductionOccurrenceCorrespondence reduction) pick))) (stampOccurs inDomain))

||| Every actual parent link from a retained birth stays inside the same
||| input domain. The parent cannot have been withdrawn: the surviving
||| checked insertion still requires a real birth of that exact raw parent,
||| and original raw uniqueness pins it to the scanner's authentic stamp.
export
0 retainedParentInAddressDomain : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (original : Transitions initial end) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex original index events ->
  CanonicalizationPremises name key world error value protocol ne ke original ->
  UniqueRawNameInsertions name key world error value ne ke original ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (parent : RegistrationGeneration name **
    (registrationLink event = Just (parent, eventChildPosition event), RetainedBirthDomain original events parent,
     LT (generationBirthOrdinal parent) (generationBirthOrdinal (eventChildGeneration event))))
retainedParentInAddressDomain {name} {key} {world} {error} {value} ne ke protocol original {events} scan premises unique reduction event listed =
  case nativeParentBeforeRetained ne ke original (replayAligned (chainReplayCapital premises)) scan event listed of
    (stamp ** (link, native, smaller)) => case retainedInputSurvivesReduction scan reduction event listed of
      (remaining ** _) => (stamp ** (link, locate native remaining, smaller))
  where
    0 locate : {stamp : RegistrationGeneration name} ->
      CurrentGenerationBirth name key world error value original (eventParent event) stamp ->
      LocatedGeneratedRegistration (eventChild event) (eventParent event) (eventComponent event) (reducedTrace reduction) ->
      RetainedBirthDomain original events stamp
    locate native remaining = case birthAtScopeUse ne ke (replayAligned (chainReplayCapital (reducedPremises reduction)))
        (replayInitialEmpty (chainReplayCapital (reducedPremises reduction))) (eventParent event)
        (generatedRegistrationActionOccurrence remaining) NeedsParent of
      (role ** component ** reached) => replace {p = RetainedBirthDomain original events}
        (trans (cong (MkRegistrationGeneration (eventParent event))
          (uniqueInsertionPosition unique (eventParent event) role (currentBirthParent native) component (currentBirthComponent native)
            (replayActionOrigin (reductionOccurrenceCorrespondence reduction) reached) (currentLocatedBirth native)))
          (sym (currentBirthStampExact native)))
        (reducedBirthInAddressDomain ne ke protocol original scan premises reduction role reached)

private
0 sameSiteAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  {a, b : Action name key value world error} -> (x : LocatedActionOccurrence a trace) -> (y : LocatedActionOccurrence b trace) ->
  locatedActionOrdinal x = locatedActionOrdinal y -> a = b
sameSiteAction {name} {key} {world} {error} {value} trace {a} {b} x y same = justInjective
  (trans (sym (rawClosingActionAtLocated name key world error value trace a x))
    (trans (cong (\site => rawClosingActionAt name key world error value site trace) same)
      (rawClosingActionAtLocated name key world error value trace b y)))

private
0 childNotRootBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b : name} -> {x, y : Component key value world error} ->
  Not (the (Action name key value world error) (OInsert a Root x) = OInsert a (ChildOf b) y)
childNotRootBirth Refl impossible

private
0 retainedGenerationNotRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, end : SystemState name key value world error} -> {original : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex original index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  Not (Elem (eventChildGeneration event) (rootBirthAnchors 0 original))
retainedGenerationNotRoot {original} scan event listed root =
  case retainedAtNativeBirth (l3r22LocateRetainedCut scan event listed) of
    (birth ** stamped) => case rootBirthAnchorSound 0 original (registrationGeneration birth)
        (replace {p = \stamp => Elem stamp (rootBirthAnchors 0 original)} (sym stamped) root) of
      (_ ** hit ** exact) => childNotRootBirth (sameSiteAction original hit
        (generatedRegistrationActionOccurrence birth) (sym exact))

||| Recursing on authenticated earlier native births gives every retained
||| generation a real root anchor, not a default value or a supplied path.
export
0 nativeBirthRooted : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (original : Transitions initial end) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex original index events ->
  CanonicalizationPremises name key world error value protocol ne ke original ->
  UniqueRawNameInsertions name key world error value ne ke original ->
  ClosingFreeReduction name key world error value protocol ne ke original ->
  (eq : DecEq (RegistrationGeneration name)) -> (stamp : RegistrationGeneration name) -> RetainedBirthDomain original events stamp ->
  (path : BirthAddress ** RootedBirth (\s => rootAnchorIndex eq s (rootBirthAnchors 0 original))
    (\s => retainedLink eq s events) stamp path)
nativeBirthRooted {name} {key} {world} {error} {value} ne ke protocol original {events} scan premises unique reduction eq stamp has =
  descend (generationBirthOrdinal stamp) stamp reflexive has
  where
    0 descend : (fuel : Nat) -> (stamp : RegistrationGeneration name) -> LTE (generationBirthOrdinal stamp) fuel ->
      RetainedBirthDomain original events stamp ->
      (path : BirthAddress ** RootedBirth (\s => rootAnchorIndex eq s (rootBirthAnchors 0 original))
        (\s => retainedLink eq s events) stamp path)
    descend fuel stamp _ (Left root) = case anchorIndexFromMember eq stamp (rootBirthAnchors 0 original) root of
      (slot ** anchored) => (RootAnchor slot ** AtExternalAnchor anchored)
    descend fuel stamp enough (Right child) = case stampAtEvent events child of
      (event ** (listed, exact)) => case retainedParentInAddressDomain ne ke protocol original scan premises unique reduction event listed of
        (parent ** (link, domain, smaller)) => build fuel stamp enough event listed exact parent link domain smaller
      where
        0 build : (fuel : Nat) -> (stamp : RegistrationGeneration name) -> LTE (generationBirthOrdinal stamp) fuel ->
          (event : RegistrationEvent name key world error value) -> Elem event events -> eventChildGeneration event = stamp ->
          (parent : RegistrationGeneration name) -> registrationLink event = Just (parent, eventChildPosition event) ->
          RetainedBirthDomain original events parent -> LT (generationBirthOrdinal parent) (generationBirthOrdinal (eventChildGeneration event)) ->
          (path : BirthAddress ** RootedBirth (\s => rootAnchorIndex eq s (rootBirthAnchors 0 original))
            (\s => retainedLink eq s events) stamp path)
        build Z stamp enough event listed exact parent link domain smaller = void (succNotLTEzero (transitive smaller
          (replace {p = \o => LTE o Z} (sym (cong generationBirthOrdinal exact)) enough)))
        build (S fuel) stamp enough event listed exact parent link domain smaller =
          case descend fuel parent (fromLteSucc (transitive smaller (replace {p = \o => LTE o (S fuel)}
              (sym (cong generationBirthOrdinal exact)) enough))) domain of
            (path ** rooted) => (GeneratedAnchor path (eventChildPosition event) ** AtRegistrationSlot
              (anchorIndexEmpty eq stamp (rootBirthAnchors 0 original) (\root => retainedGenerationNotRoot scan event listed
                (replace {p = \s => Elem s (rootBirthAnchors 0 original)} (sym exact) root)))
              (trans (cong (\seen => seen >>= registrationLink)
                (trans (cong (\s => retainedEventAt eq s events) (sym exact)) (nativeRetainedEventRead eq scan unique event listed))) link)
              (replace {p = LT (generationBirthOrdinal parent)} (cong generationBirthOrdinal exact) smaller) rooted)

export
0 nativeDomainOrdinalBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  (stamp : RegistrationGeneration name) -> RetainedBirthDomain trace events stamp -> LT (generationBirthOrdinal stamp) (transitionCount trace)
nativeDomainOrdinalBound trace scan stamp (Left root) = case rootBirthAnchorSound 0 trace stamp root of
  (_ ** at ** exact) => replace {p = \earlier => LT earlier (transitionCount trace)} (sym exact) (o19LocatedOrdinalBound at)
nativeDomainOrdinalBound trace {events} scan stamp (Right kept) = case stampAtEvent events kept of
  (event ** (listed, exact)) => case retainedAtNativeBirth (l3r22LocateRetainedCut scan event listed) of
    (birth ** stamped) => replace {p = \earlier => LT earlier (transitionCount trace)} (cong generationBirthOrdinal (trans stamped exact))
      (o19LocatedOrdinalBound (generatedRegistrationActionOccurrence birth))

export
0 nativeDomainBirthLocation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  (stamp : RegistrationGeneration name) -> RetainedBirthDomain trace events stamp ->
  CurrentGenerationBirth name key world error value trace (generationName stamp) stamp
nativeDomainBirthLocation trace scan stamp (Left root) = case rootBirthAnchorSound 0 trace stamp root of
  (component ** at ** exact) => MkCurrentGenerationBirth Root component at (saturate stamp exact)
  where
    0 saturate : (stamp : RegistrationGeneration name) -> {site : Nat} -> generationBirthOrdinal stamp = site ->
      stamp = MkRegistrationGeneration (generationName stamp) site
    saturate (MkRegistrationGeneration actor check) exact = cong (MkRegistrationGeneration actor) exact
nativeDomainBirthLocation {name} {key} {world} {error} {value} trace {events} scan stamp (Right kept) = case stampAtEvent events kept of
  (event ** (listed, exact)) => case retainedAtNativeBirth (l3r22LocateRetainedCut scan event listed) of
    (birth ** stamped) => replace {p = \generation => CurrentGenerationBirth name key world error value trace (generationName generation) generation}
      (trans stamped exact)
      (MkCurrentGenerationBirth (ChildOf (eventParent event)) (eventComponent event) (generatedRegistrationActionOccurrence birth) Refl)

export
0 nativeDomainRawInjective : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (x, y : RegistrationGeneration name) -> RetainedBirthDomain trace events x -> RetainedBirthDomain trace events y ->
  generationName x = generationName y -> x = y
nativeDomainRawInjective {name} {key} {world} {error} {value} trace scan unique x y left right same =
  physical (nativeDomainBirthLocation trace scan x left) (nativeDomainBirthLocation trace scan y right) same
  where
    0 physical : {a, b : name} -> CurrentGenerationBirth name key world error value trace a x ->
      CurrentGenerationBirth name key world error value trace b y -> a = b -> x = y
    physical {a} (MkCurrentGenerationBirth p cx atX stampX) (MkCurrentGenerationBirth q cy atY stampY) Refl =
      trans stampX (trans (cong (MkRegistrationGeneration a) (uniqueInsertionPosition unique a p q cx cy atX atY)) (sym stampY))
