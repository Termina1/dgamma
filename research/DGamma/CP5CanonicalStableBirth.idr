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
import Decidable.Equality

%default total
%unbound_implicits off

private
rootStampAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> Action name key value world error -> Maybe (RegistrationGeneration name)
rootStampAt site (OInsert root Root _) = Just (MkRegistrationGeneration root site)
rootStampAt _ _ = Nothing

private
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

private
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
