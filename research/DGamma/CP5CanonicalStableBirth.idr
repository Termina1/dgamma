module DGamma.CP5CanonicalStableBirth

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

public export
rootStampAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> Action name key value world error -> Maybe (RegistrationGeneration name)
rootStampAt site (OInsert root Root _) = Just (MkRegistrationGeneration root site)
rootStampAt _ _ = Nothing

public export
keepRootStamp : {name : Type} -> Maybe (RegistrationGeneration name) ->
  List (RegistrationGeneration name) -> List (RegistrationGeneration name)
keepRootStamp Nothing later = later
keepRootStamp (Just anchor) later = anchor :: later

||| Native ordinals select the authentic generation, but its anchor is its
||| list index among *external births*. Intervening controls and lifecycle
||| occurrences do not consume anchors.
public export
0 rootBirthAnchors : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  Nat -> Transitions initial final -> List (RegistrationGeneration name)
rootBirthAnchors physical NoTransitions = []
rootBirthAnchors physical (MoreTransitions edge later) =
  keepRootStamp (rootStampAt physical (transitionAction edge)) (rootBirthAnchors (S physical) later)

private
0 noExternalRootStamp : {name, key, world, error : Type} -> {value : key -> Type} ->
  (physical : Nat) -> (action : Action name key value world error) ->
  isExternalRootBirthAction action = False -> rootStampAt physical action = Nothing
noExternalRootStamp _ (OInsert _ Root _) Refl impossible
noExternalRootStamp _ (OInsert _ (ChildOf _) _) _ = Refl
noExternalRootStamp _ (ORetire _) _ = Refl
noExternalRootStamp _ (ORemove _) _ = Refl
noExternalRootStamp _ (LBegin _) _ = Refl
noExternalRootStamp _ (LAdvance _) _ = Refl
noExternalRootStamp _ (LDivert _) _ = Refl
noExternalRootStamp _ (LUnload _) _ = Refl
noExternalRootStamp _ (LLeave _) _ = Refl

||| The literal root projection determines the same anchors independently of
||| which trace supplies their physical birth stamps (including dead roots).
export
0 matchedRootBirthAnchors : {name, key, world, error : Type} -> {value : key -> Type} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {left : Transitions firstL endL} -> {right : Transitions firstR endR} ->
  {mapping : RegistrationGenerationBijection name} -> {siteL, siteR : Nat} ->
  ExternalRootBirthCorrespondence mapping siteL left siteR right ->
  map (generationForward mapping) (rootBirthAnchors siteL left) = rootBirthAnchors siteR right
matchedRootBirthAnchors ExternalRootBirthCorrespondenceEnd = Refl
matchedRootBirthAnchors {siteL} (SkipLeftNonExternalRootBirth act _ _ exact no next) =
  rewrite exact in rewrite noExternalRootStamp siteL act no in matchedRootBirthAnchors next
matchedRootBirthAnchors {siteR} (SkipRightNonExternalRootBirth act _ _ exact no next) =
  rewrite exact in rewrite noExternalRootStamp siteR act no in matchedRootBirthAnchors next
matchedRootBirthAnchors (MatchExternalRootBirth _ _ _ _ exactL exactR moved next) =
  rewrite exactL in rewrite exactR in cong2 (::) moved (matchedRootBirthAnchors next)

private
0 generationInjective : {name : Type} -> (mapping : RegistrationGenerationBijection name) ->
  {x, y : RegistrationGeneration name} -> generationForward mapping x = generationForward mapping y -> x = y
generationInjective mapping {x} {y} exact = trans (sym (generationLeftInverse mapping x))
  (trans (cong (generationBackward mapping) exact) (generationLeftInverse mapping y))

public export
rootAnchorIndex : {name : Type} -> (eq : DecEq (RegistrationGeneration name)) ->
  RegistrationGeneration name -> List (RegistrationGeneration name) -> Maybe Nat
rootAnchorIndex _ _ [] = Nothing
rootAnchorIndex eq stamp (here :: later) = case decEq @{eq} stamp here of
  Yes _ => Just Z
  No _ => map S (rootAnchorIndex eq stamp later)

export
0 rootAnchorStable : {name : Type} -> (eq : DecEq (RegistrationGeneration name)) ->
  (mapping : RegistrationGenerationBijection name) -> (stamp : RegistrationGeneration name) ->
  (roots : List (RegistrationGeneration name)) ->
  rootAnchorIndex eq stamp roots = rootAnchorIndex eq (generationForward mapping stamp) (map (generationForward mapping) roots)
rootAnchorStable eq mapping stamp [] = Refl
rootAnchorStable eq mapping stamp (here :: later) with (decEq @{eq} stamp here)
  rootAnchorStable eq mapping stamp (stamp :: later) | Yes Refl with (decEq @{eq} (generationForward mapping stamp) (generationForward mapping stamp))
    rootAnchorStable eq mapping stamp (stamp :: later) | Yes Refl | Yes _ = Refl
    rootAnchorStable eq mapping stamp (stamp :: later) | Yes Refl | No distinct = void (distinct Refl)
  rootAnchorStable eq mapping stamp (here :: later) | No distinct with (decEq @{eq} (generationForward mapping stamp) (generationForward mapping here))
    rootAnchorStable eq mapping stamp (here :: later) | No distinct | Yes exact = void (distinct (generationInjective mapping exact))
    rootAnchorStable eq mapping stamp (here :: later) | No distinct | No _ = cong (map S) (rootAnchorStable eq mapping stamp later)

public export
retainedEventAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq (RegistrationGeneration name) -> RegistrationGeneration name ->
  List (RegistrationEvent name key world error value) -> Maybe (RegistrationEvent name key world error value)
retainedEventAt _ _ [] = Nothing
retainedEventAt eq stamp (here :: later) = case decEq @{eq} stamp (eventChildGeneration here) of
  Yes _ => Just here
  No _ => retainedEventAt eq stamp later

export
0 retainedEventFound : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq (RegistrationGeneration name)) -> (stamp : RegistrationGeneration name) ->
  (events : List (RegistrationEvent name key world error value)) -> {event : RegistrationEvent name key world error value} ->
  retainedEventAt eq stamp events = Just event -> (Elem event events, eventChildGeneration event = stamp)
retainedEventFound eq stamp [] Refl impossible
retainedEventFound eq stamp (here :: later) found with (decEq @{eq} stamp (eventChildGeneration here))
  retainedEventFound eq stamp (here :: later) found | Yes seen = case justInjective found of
    Refl => (Here, sym seen)
  retainedEventFound eq stamp (here :: later) found | No _ = case retainedEventFound eq stamp later found of
    (inside, exact) => (There inside, exact)

private
0 retainedEventRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq (RegistrationGeneration name)) ->
  (events : List (RegistrationEvent name key world error value)) ->
  ((x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events ->
    eventChildGeneration x = eventChildGeneration y -> x = y) ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  retainedEventAt eq (eventChildGeneration event) events = Just event
retainedEventRead eq [] _ event none = void (uninhabited none)
retainedEventRead eq (head :: later) unique event member with (decEq @{eq} (eventChildGeneration event) (eventChildGeneration head))
  retainedEventRead eq (head :: later) unique event member | Yes same = cong Just (unique head event Here member (sym same))
  retainedEventRead eq (event :: later) unique event Here | No distinct = void (distinct Refl)
  retainedEventRead eq (head :: later) unique event (There member) | No _ =
    retainedEventRead eq later (\x, y, px, py => unique x y (There px) (There py)) event member

public export
registrationLink : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationEvent name key world error value -> Maybe (RegistrationGeneration name, Nat)
registrationLink event = map (\a => (activationParentGeneration a, eventChildPosition event)) (eventParentActivation event)

public export
retainedLink : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq (RegistrationGeneration name) -> RegistrationGeneration name ->
  List (RegistrationEvent name key world error value) -> Maybe (RegistrationGeneration name, Nat)
retainedLink eq stamp events = retainedEventAt eq stamp events >>= registrationLink

private
moveLink : {name : Type} -> RegistrationGenerationBijection name -> (RegistrationGeneration name, Nat) -> (RegistrationGeneration name, Nat)
moveLink mapping (parent, slot) = (generationForward mapping parent, slot)

private
0 matchingLinks : {name, key, world, error : Type} -> {value : key -> Type} ->
  {mapping : RegistrationGenerationBijection name} -> {x, y : RegistrationEvent name key world error value} ->
  RegistrationEventMatch mapping x y ->
  map (moveLink mapping) (registrationLink x) = registrationLink y
matchingLinks {mapping} paired = rewrite leftActivationPresent paired in rewrite rightActivationPresent paired in
  cong Just (cong2 (,) (matchedParentGeneration paired) (matchedPerActivationPosition paired))

||| The parent link is keyed by the exact generation but carries *only* its
||| registration position in the surviving parent episode. No chronological
||| ordering of distinct parents' slots is asserted.
export
0 pairedRetainedLinks : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq (RegistrationGeneration name)) -> (mapping : RegistrationGenerationBijection name) ->
  (ls, rs : List (RegistrationEvent name key world error value)) -> O20ChronologyPairing mapping ls rs ->
  ((x, y : RegistrationEvent name key world error value) -> Elem x ls -> Elem y ls ->
    eventChildGeneration x = eventChildGeneration y -> x = y) ->
  ((x, y : RegistrationEvent name key world error value) -> Elem x rs -> Elem y rs ->
    eventChildGeneration x = eventChildGeneration y -> x = y) ->
  (stamp : RegistrationGeneration name) ->
  map (moveLink mapping) (retainedLink eq stamp ls) =
    retainedLink eq (generationForward mapping stamp) rs
pairedRetainedLinks {name} {key} {world} {error} {value} eq mapping ls rs paired uniqueL uniqueR stamp =
  phase (retainedEventAt eq stamp ls) Refl (retainedEventAt eq (generationForward mapping stamp) rs) Refl
  where
    0 toLeft : (event : RegistrationEvent name key world error value) -> Elem event rs ->
      eventChildGeneration event = generationForward mapping stamp ->
      (peer : RegistrationEvent name key world error value ** (Elem peer ls, eventChildGeneration peer = stamp))
    toLeft event from exact = case o20ChronologyRightCovered paired event from of
      (peer ** (to, matched)) => (peer ** (to, generationInjective mapping (trans (matchedChildGeneration matched) exact)))

    0 phase : (lhs : Maybe (RegistrationEvent name key world error value)) -> retainedEventAt eq stamp ls = lhs ->
      (rhs : Maybe (RegistrationEvent name key world error value)) -> retainedEventAt eq (generationForward mapping stamp) rs = rhs ->
      map (moveLink mapping) (lhs >>= registrationLink) = (rhs >>= registrationLink)
    phase Nothing _ Nothing _ = Refl
    phase Nothing no (Just event) yes = case retainedEventFound eq (generationForward mapping stamp) rs yes of
      (from, exact) => case toLeft event from exact of
        (peer ** (to, same)) => void (nothingIsNotJust (trans (sym no) (trans
          (cong (\keyAt => retainedEventAt eq keyAt ls) (sym same)) (retainedEventRead eq ls uniqueL peer to))))
    phase (Just event) yes rhs reported = case retainedEventFound eq stamp ls yes of
      (from, exact) => case o20ChronologyLeftCovered paired event from of
        (peer ** (to, matched)) => trans (matchingLinks {mapping} {x = event} {y = peer} matched)
          (cong (\seen => seen >>= registrationLink) (trans (sym (trans
            (cong (\keyAt => retainedEventAt eq (generationForward mapping keyAt) rs) (sym exact))
            (trans (cong (\keyAt => retainedEventAt eq keyAt rs) (matchedChildGeneration matched))
              (retainedEventRead eq rs uniqueR peer to)))) reported))

||| A semantic birth address: fixed external birth slot, then the local
||| registration positions down its retained ancestry. These constructors
||| cannot mention any raw name, opening, or physical birth ordinal.
public export
data BirthAddress = RootAnchor Nat | GeneratedAnchor BirthAddress Nat

public export
stableBirthAddress : {name : Type} ->
  (roots : RegistrationGeneration name -> Maybe Nat) ->
  (links : RegistrationGeneration name -> Maybe (RegistrationGeneration name, Nat)) ->
  Nat -> RegistrationGeneration name -> Maybe BirthAddress
stableBirthAddress roots links Z stamp = map RootAnchor (roots stamp)
stableBirthAddress roots links (S fuel) stamp = case roots stamp of
  Just anchor => Just (RootAnchor anchor)
  Nothing => case links stamp of
    Nothing => Nothing
    Just (parent, slot) => map (\path => GeneratedAnchor path slot) (stableBirthAddress roots links fuel parent)

||| Equivariance of the actual address lookup, including its negative result.
||| Roots use the literal input matching, while links use retained-generation
||| coverage rather than any assumed match of physical birth ordinals.
export
0 stableBirthAddressCommutes : {name : Type} -> (mapping : RegistrationGenerationBijection name) ->
  (rootsL, rootsR : RegistrationGeneration name -> Maybe Nat) ->
  (linksL, linksR : RegistrationGeneration name -> Maybe (RegistrationGeneration name, Nat)) ->
  ((stamp : RegistrationGeneration name) -> rootsL stamp = rootsR (generationForward mapping stamp)) ->
  ((stamp : RegistrationGeneration name) -> map (moveLink mapping) (linksL stamp) = linksR (generationForward mapping stamp)) ->
  (fuel : Nat) -> (stamp : RegistrationGeneration name) ->
  stableBirthAddress rootsL linksL fuel stamp = stableBirthAddress rootsR linksR fuel (generationForward mapping stamp)
stableBirthAddressCommutes mapping rootsL rootsR linksL linksR roots links Z stamp = cong (map RootAnchor) (roots stamp)
stableBirthAddressCommutes {name} mapping rootsL rootsR linksL linksR roots links (S fuel) stamp =
  anchor (rootsL stamp) Refl
  where
    0 next : (observed : Maybe (RegistrationGeneration name, Nat)) -> linksL stamp = observed ->
      rootsL stamp = Nothing -> stableBirthAddress rootsL linksL (S fuel) stamp =
        stableBirthAddress rootsR linksR (S fuel) (generationForward mapping stamp)
    next Nothing seen absent = rewrite absent in rewrite sym (roots stamp) in rewrite absent in
      rewrite seen in rewrite sym (links stamp) in rewrite seen in Refl
    next (Just (parent, slot)) seen absent = rewrite absent in rewrite sym (roots stamp) in rewrite absent in
      rewrite seen in rewrite sym (links stamp) in rewrite seen in
      cong (map (\path => GeneratedAnchor path slot))
        (stableBirthAddressCommutes mapping rootsL rootsR linksL linksR roots links fuel parent)

    0 anchor : (observed : Maybe Nat) -> rootsL stamp = observed ->
      stableBirthAddress rootsL linksL (S fuel) stamp = stableBirthAddress rootsR linksR (S fuel) (generationForward mapping stamp)
    anchor Nothing absent = next (linksL stamp) Refl absent
    anchor (Just i) seen = rewrite sym (roots stamp) in rewrite seen in Refl

export
0 nativeBirthAddressesAgree : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (eq : DecEq (RegistrationGeneration name)) -> (fuel : Nat) -> (stamp : RegistrationGeneration name) ->
  stableBirthAddress (\s => rootAnchorIndex eq s (rootBirthAnchors 0 left)) (\s => retainedLink eq s (leftChronology births)) fuel stamp =
  stableBirthAddress (\s => rootAnchorIndex eq s (rootBirthAnchors 0 right)) (\s => retainedLink eq s (rightChronology births))
    fuel (generationForward (generatedGenerationBijection inputs) stamp)
nativeBirthAddressesAgree {name} {key} {world} {error} {value} {left} {right} inputs uniqueL uniqueR births eq fuel stamp =
  stableBirthAddressCommutes (generatedGenerationBijection inputs)
    (\s => rootAnchorIndex eq s (rootBirthAnchors 0 left)) (\s => rootAnchorIndex eq s (rootBirthAnchors 0 right))
    (\s => retainedLink eq s (leftChronology births)) (\s => retainedLink eq s (rightChronology births))
    (\s => trans (rootAnchorStable eq (generatedGenerationBijection inputs) s (rootBirthAnchors 0 left))
      (cong (rootAnchorIndex eq (generationForward (generatedGenerationBijection inputs) s))
        (matchedRootBirthAnchors (externalRootGenerationsCoupled inputs))))
    (pairedRetainedLinks eq (generatedGenerationBijection inputs) (leftChronology births) (rightChronology births)
      (chronologyPairing births) leftStamp rightStamp) fuel stamp
  where
    0 leftStamp : (x, y : RegistrationEvent name key world error value) -> Elem x (leftChronology births) -> Elem y (leftChronology births) ->
      eventChildGeneration x = eventChildGeneration y -> x = y
    leftStamp x y px py same = sameNamedRetainedEvent (leftChronologyScan births) uniqueL x y px py
      (trans (sym (eventStampOwnsChild (leftChronologyScan births) x px))
        (trans (cong generationName same) (eventStampOwnsChild (leftChronologyScan births) y py)))

    0 rightStamp : (x, y : RegistrationEvent name key world error value) -> Elem x (rightChronology births) -> Elem y (rightChronology births) ->
      eventChildGeneration x = eventChildGeneration y -> x = y
    rightStamp x y px py same = sameNamedRetainedEvent (rightChronologyScan births) uniqueR x y px py
      (trans (sym (eventStampOwnsChild (rightChronologyScan births) x px))
        (trans (cong generationName same) (eventStampOwnsChild (rightChronologyScan births) y py)))

||| A finite path witnesses totality of lookup. `ordinal` is used only to
||| justify recursion; positions in the result are the semantic coordinates.
public export
data RootedBirth : {name : Type} ->
  (roots : RegistrationGeneration name -> Maybe Nat) ->
  (links : RegistrationGeneration name -> Maybe (RegistrationGeneration name, Nat)) ->
  RegistrationGeneration name -> BirthAddress -> Type where
  AtExternalAnchor : {name : Type} -> {roots : RegistrationGeneration name -> Maybe Nat} ->
    {links : RegistrationGeneration name -> Maybe (RegistrationGeneration name, Nat)} ->
    {stamp : RegistrationGeneration name} -> {index : Nat} ->
    (0 anchor : roots stamp = Just index) -> RootedBirth roots links stamp (RootAnchor index)
  AtRegistrationSlot : {name : Type} -> {roots : RegistrationGeneration name -> Maybe Nat} ->
    {links : RegistrationGeneration name -> Maybe (RegistrationGeneration name, Nat)} ->
    {stamp, parent : RegistrationGeneration name} -> {address : BirthAddress} -> {position : Nat} ->
    (0 notRoot : roots stamp = Nothing) -> (0 link : links stamp = Just (parent, position)) ->
    (0 smaller : LT (generationBirthOrdinal parent) (generationBirthOrdinal stamp)) ->
    RootedBirth roots links parent address -> RootedBirth roots links stamp (GeneratedAnchor address position)

export
0 rootedBirthReadsBack : {name : Type} -> {roots : RegistrationGeneration name -> Maybe Nat} ->
  {links : RegistrationGeneration name -> Maybe (RegistrationGeneration name, Nat)} ->
  {stamp : RegistrationGeneration name} -> {address : BirthAddress} ->
  (fuel : Nat) -> LTE (generationBirthOrdinal stamp) fuel -> RootedBirth roots links stamp address ->
  stableBirthAddress roots links fuel stamp = Just address
rootedBirthReadsBack Z _ (AtExternalAnchor root) = cong (map RootAnchor) root
rootedBirthReadsBack (S fuel) _ (AtExternalAnchor root) = rewrite root in Refl
rootedBirthReadsBack Z enough (AtRegistrationSlot _ _ smaller _) = void (succNotLTEzero (transitive smaller enough))
rootedBirthReadsBack (S fuel) enough (AtRegistrationSlot notRoot link smaller previous) =
  rewrite notRoot in rewrite link in rewrite rootedBirthReadsBack fuel (fromLteSucc (transitive smaller enough)) previous in Refl

export
0 rootedBirthAddressInjective : {name : Type} -> {roots : RegistrationGeneration name -> Maybe Nat} ->
  {links : RegistrationGeneration name -> Maybe (RegistrationGeneration name, Nat)} ->
  ((a, b : RegistrationGeneration name) -> (site : Nat) -> roots a = Just site -> roots b = Just site -> a = b) ->
  ((a, b, parent : RegistrationGeneration name) -> (slot : Nat) -> links a = Just (parent, slot) -> links b = Just (parent, slot) -> a = b) ->
  {a, b : RegistrationGeneration name} -> {address : BirthAddress} ->
  RootedBirth roots links a address -> RootedBirth roots links b address -> a = b
rootedBirthAddressInjective root link {a} {b} (AtExternalAnchor {index} atA) (AtExternalAnchor atB) = root a b index atA atB
rootedBirthAddressInjective root link {a} {b} (AtRegistrationSlot {parent} {position} _ atA _ upA)
    (AtRegistrationSlot {parent = other} _ atB _ upB) = link a b parent position atA
  (trans atB (cong (\owner => Just (owner, position)) (sym (rootedBirthAddressInjective root link upA upB))))

export
0 rootIndexInjective : {name : Type} -> (eq : DecEq (RegistrationGeneration name)) ->
  (roots : List (RegistrationGeneration name)) -> (a, b : RegistrationGeneration name) -> (site : Nat) ->
  rootAnchorIndex eq a roots = Just site -> rootAnchorIndex eq b roots = Just site -> a = b
rootIndexInjective eq [] _ _ site Refl _ impossible
rootIndexInjective eq (head :: tail) a b site atA atB with (decEq @{eq} a head)
  rootIndexInjective eq (head :: tail) a b site atA atB | Yes sameA with (decEq @{eq} b head)
    rootIndexInjective eq (head :: tail) a b site atA atB | Yes sameA | Yes sameB = trans sameA (sym sameB)
    rootIndexInjective eq (head :: tail) a b site atA atB | Yes sameA | No _ = void (zeroNext _ (trans atB (sym atA)))
      where
        0 zeroNext : (found : Maybe Nat) -> map S found = Just Z -> Void
        zeroNext Nothing Refl impossible
        zeroNext (Just _) Refl impossible
  rootIndexInjective eq (head :: tail) a b site atA atB | No _ with (decEq @{eq} b head)
    rootIndexInjective eq (head :: tail) a b site atA atB | No _ | Yes _ = void (zeroNext _ (trans atA (sym atB)))
      where
        0 zeroNext : (found : Maybe Nat) -> map S found = Just Z -> Void
        zeroNext Nothing Refl impossible
        zeroNext (Just _) Refl impossible
    rootIndexInjective eq (head :: tail) a b site atA atB | No _ | No _ =
      case peel (rootAnchorIndex eq a tail) site atA of
        (smaller ** (sameA, aFound)) => case peel (rootAnchorIndex eq b tail) site atB of
          (other ** (sameB, bFound)) => rootIndexInjective eq tail a b smaller aFound
            (trans bFound (cong (Just . pred) (trans sameB (sym sameA))))
      where
        0 peel : (seen : Maybe Nat) -> (site : Nat) -> map S seen = Just site ->
          (earlier : Nat ** (S earlier = site, seen = Just earlier))
        peel Nothing _ Refl impossible
        peel (Just n) _ seen = (n ** (justInjective seen, Refl))

export
0 anchorIndexFromMember : {name : Type} -> (eq : DecEq (RegistrationGeneration name)) ->
  (stamp : RegistrationGeneration name) -> (roots : List (RegistrationGeneration name)) ->
  Elem stamp roots -> (index : Nat ** rootAnchorIndex eq stamp roots = Just index)
anchorIndexFromMember _ _ [] none = void (uninhabited none)
anchorIndexFromMember eq stamp (here :: later) member with (decEq @{eq} stamp here)
  anchorIndexFromMember eq stamp (here :: later) member | Yes _ = (Z ** Refl)
  anchorIndexFromMember eq stamp (stamp :: later) Here | No distinct = void (distinct Refl)
  anchorIndexFromMember eq stamp (here :: later) (There member) | No _ =
    case anchorIndexFromMember eq stamp later member of
      (index ** found) => (S index ** cong (map S) found)

export
0 anchorIndexEmpty : {name : Type} -> (eq : DecEq (RegistrationGeneration name)) ->
  (stamp : RegistrationGeneration name) -> (roots : List (RegistrationGeneration name)) ->
  Not (Elem stamp roots) -> rootAnchorIndex eq stamp roots = Nothing
anchorIndexEmpty _ _ [] _ = Refl
anchorIndexEmpty eq stamp (here :: later) absent with (decEq @{eq} stamp here)
  anchorIndexEmpty eq stamp (stamp :: later) absent | Yes Refl = void (absent Here)
  anchorIndexEmpty eq stamp (here :: later) absent | No _ = cong (map S) (anchorIndexEmpty eq stamp later (absent . There))

||| A root anchor is the exact O-Insert root occurrence, not a row guessed
||| from the endpoint (which may already have removed it).
export
0 rootBirthAnchorSound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> (physical : Nat) ->
  (trace : Transitions initial final) -> (stamp : RegistrationGeneration name) ->
  Elem stamp (rootBirthAnchors physical trace) ->
  (component : Component key value world error **
    hit : LocatedActionOccurrence (OInsert (generationName stamp) Root component) trace **
    generationBirthOrdinal stamp = physical + locatedActionOrdinal hit)
rootBirthAnchorSound _ NoTransitions stamp none = void (uninhabited none)
rootBirthAnchorSound {name} {key} {world} {error} {value} physical
    (MoreTransitions {first} {middle} edge rest) stamp member = check (transitionAction edge) Refl stamp member
  where
    0 prepend : (stamp : RegistrationGeneration name) -> (component : Component key value world error) ->
      (hit : LocatedActionOccurrence (OInsert (generationName stamp) Root component) rest) ->
      generationBirthOrdinal stamp = S physical + locatedActionOrdinal hit ->
      (out : LocatedActionOccurrence (OInsert (generationName stamp) Root component) (MoreTransitions edge rest) **
        generationBirthOrdinal stamp = physical + locatedActionOrdinal out)
    prepend stamp component (MkLocatedActionOccurrence before afterState prior found suffix shape split) exact =
      (MkLocatedActionOccurrence before afterState (MoreTransitions edge prior) found suffix shape (cong (MoreTransitions edge) split) **
        trans exact (plusSuccRightSucc physical (transitionCount prior)))

    0 later : (stamp : RegistrationGeneration name) -> Elem stamp (rootBirthAnchors (S physical) rest) ->
      (component : Component key value world error **
       hit : LocatedActionOccurrence (OInsert (generationName stamp) Root component) (MoreTransitions edge rest) **
       generationBirthOrdinal stamp = physical + locatedActionOrdinal hit)
    later stamp member = case rootBirthAnchorSound (S physical) rest stamp member of
      (component ** birth ** exact) => (component ** prepend stamp component birth exact)

    0 check : (action : Action name key value world error) -> transitionAction edge = action ->
      (stamp : RegistrationGeneration name) -> Elem stamp (keepRootStamp (rootStampAt physical action) (rootBirthAnchors (S physical) rest)) ->
      (component : Component key value world error **
       hit : LocatedActionOccurrence (OInsert (generationName stamp) Root component) (MoreTransitions edge rest) **
       generationBirthOrdinal stamp = physical + locatedActionOrdinal hit)
    check (OInsert actor Root component) exact (MkRegistrationGeneration actor _) Here =
      (component ** MkLocatedActionOccurrence first middle NoTransitions edge rest exact Refl ** sym (plusZeroRightNeutral physical))
    check (OInsert _ Root _) _ stamp (There member) = later stamp member
    check (OInsert _ (ChildOf _) _) _ stamp member = later stamp member
    check (ORetire _) _ stamp member = later stamp member
    check (ORemove _) _ stamp member = later stamp member
    check (LBegin _) _ stamp member = later stamp member
    check (LAdvance _) _ stamp member = later stamp member
    check (LDivert _) _ stamp member = later stamp member
    check (LUnload _) _ stamp member = later stamp member
    check (LLeave _) _ stamp member = later stamp member

private
0 keepRootMember : {name : Type} -> {stamp : RegistrationGeneration name} ->
  (observed : Maybe (RegistrationGeneration name)) -> (later : List (RegistrationGeneration name)) ->
  Elem stamp later -> Elem stamp (keepRootStamp observed later)
keepRootMember Nothing later member = member
keepRootMember (Just _) later member = There member

export
0 rootBirthAnchorComplete : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (physical : Nat) -> {actor : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert actor Root component) trace) ->
  Elem (MkRegistrationGeneration actor (physical + locatedActionOrdinal birth)) (rootBirthAnchors physical trace)
rootBirthAnchorComplete {name} {key} {world} {error} {value} physical {actor} {component}
    (MkLocatedActionOccurrence cut afterState prior edge rest shape split) =
  replace {p = \tape => Elem (MkRegistrationGeneration actor (physical + transitionCount prior)) (rootBirthAnchors physical tape)}
    split (walk physical prior)
  where
    0 walk : {first : SystemState name key value world error} -> (start : Nat) -> (before : Transitions first cut) ->
      Elem (MkRegistrationGeneration actor (start + transitionCount before))
        (rootBirthAnchors start (appendTransitions before (MoreTransitions edge rest)))
    walk start NoTransitions = rewrite plusZeroRightNeutral start in rewrite shape in Here
    walk start (MoreTransitions head tail) = replace {p = \site => Elem (MkRegistrationGeneration actor site)
      (rootBirthAnchors start (MoreTransitions head (appendTransitions tail (MoreTransitions edge rest))))}
      (plusSuccRightSucc start (transitionCount tail))
      (keepRootMember (rootStampAt start (transitionAction head)) _ (walk (S start) tail))

export
0 nativeRetainedEventRead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {trace : Transitions initial final} -> {events : List (RegistrationEvent name key world error value)} ->
  {index : RegistrationIndexState name} -> (eq : DecEq (RegistrationGeneration name)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  UniqueRawNameInsertions name key world error value ne ke trace ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  retainedEventAt eq (eventChildGeneration event) events = Just event
nativeRetainedEventRead eq scan unique event member = retainedEventRead eq _
  (\x, y, px, py, same => sameNamedRetainedEvent scan unique x y px py
    (trans (sym (eventStampOwnsChild scan x px)) (trans (cong generationName same) (eventStampOwnsChild scan y py)))) event member

||| Coupling root stamps never renames the literal orchestrator name, even
||| if the root was later physically removed.
export
0 rootBirthAnchorFixesName : {name, key, world, error : Type} -> {value : key -> Type} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {left : Transitions firstL endL} -> {right : Transitions firstR endR} ->
  {mapping : RegistrationGenerationBijection name} -> {siteL, siteR : Nat} ->
  ExternalRootBirthCorrespondence mapping siteL left siteR right -> (stamp : RegistrationGeneration name) ->
  Elem stamp (rootBirthAnchors siteL left) -> generationName (generationForward mapping stamp) = generationName stamp
rootBirthAnchorFixesName ExternalRootBirthCorrespondenceEnd stamp none = void (uninhabited none)
rootBirthAnchorFixesName {siteL} (SkipLeftNonExternalRootBirth act transition leftRest exact no next) stamp inside =
  rootBirthAnchorFixesName next stamp (replace {p = Elem stamp} (omit exact no) inside)
  where
    0 omit : transitionAction transition = act -> isExternalRootBirthAction act = False ->
      keepRootStamp (rootStampAt siteL (transitionAction transition)) (rootBirthAnchors (S siteL) leftRest) = rootBirthAnchors (S siteL) leftRest
    omit label notRoot = rewrite label in rewrite noExternalRootStamp siteL act notRoot in Refl
rootBirthAnchorFixesName (SkipRightNonExternalRootBirth _ _ _ _ _ next) stamp inside = rootBirthAnchorFixesName next stamp inside
rootBirthAnchorFixesName {name} {mapping} {siteL} (MatchExternalRootBirth {root} leftTransition leftRest _ _ exactL exactR moved next) stamp inside =
  visit (replace {p = Elem stamp} seen inside)
  where
    0 seen : keepRootStamp (rootStampAt siteL (transitionAction leftTransition)) (rootBirthAnchors (S siteL) leftRest) =
      MkRegistrationGeneration root siteL :: rootBirthAnchors (S siteL) leftRest
    seen = rewrite exactL in Refl

    0 visit : {stamp : RegistrationGeneration name} -> Elem stamp (MkRegistrationGeneration root siteL :: rootBirthAnchors (S siteL) leftRest) ->
      generationName (generationForward mapping stamp) = generationName stamp
    visit Here = cong generationName moved
    visit (There later) = rootBirthAnchorFixesName next _ later
