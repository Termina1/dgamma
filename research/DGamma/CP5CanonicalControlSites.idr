module DGamma.CP5CanonicalControlSites

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalKnownControl
import DGamma.CP5CanonicalInputRoster
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReifyControlPacket
import DGamma.CP5L3R24EmptyScanStampOwner
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
sameActor : {name : Type} -> DecEq name -> name -> name -> Bool
sameActor ne actor candidate = case decEq @{ne} actor candidate of
  Yes _ => True
  No _ => False

public export
matchesControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> Bool -> name -> Action name key value world error -> Bool
matchesControl ne kind actor (ORetire candidate) = if kind then False else sameActor ne actor candidate
matchesControl ne kind actor (ORemove candidate) = if kind then sameActor ne actor candidate else False
matchesControl ne _ _ _ = False

private
0 sameActorTrue : {name : Type} -> (ne : DecEq name) -> (actor : name) -> sameActor ne actor actor = True
sameActorTrue ne actor with (decEq @{ne} actor actor)
  sameActorTrue ne actor | Yes _ = Refl
  sameActorTrue ne actor | No absent = void (absent Refl)

private
0 sameActorReflect : {name : Type} -> (ne : DecEq name) -> (actor, candidate : name) ->
  sameActor ne actor candidate = True -> candidate = actor
sameActorReflect ne actor candidate flag with (decEq @{ne} actor candidate)
  sameActorReflect ne actor candidate flag | Yes same = sym same
  sameActorReflect ne actor candidate Refl | No _ impossible

export
0 acceptsControlSelf : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (kind : Bool) -> (actor : name) ->
  matchesControl ne kind actor (generatedOrchestrationAction name key world error value kind actor) = True
acceptsControlSelf ne False actor = sameActorTrue ne actor
acceptsControlSelf ne True actor = sameActorTrue ne actor

export
0 reflectsControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (kind : Bool) -> (actor : name) -> (action : Action name key value world error) ->
  matchesControl ne kind actor action = True -> action = generatedOrchestrationAction name key world error value kind actor
reflectsControl ne False actor (ORetire other) kept = cong ORetire (sameActorReflect ne actor other kept)
reflectsControl ne True actor (ORemove other) kept = cong ORemove (sameActorReflect ne actor other kept)
reflectsControl ne False actor (ORemove _) Refl impossible
reflectsControl ne True actor (ORetire _) Refl impossible
reflectsControl ne _ actor (OInsert _ _ _) Refl impossible
reflectsControl ne _ actor (LBegin _) Refl impossible
reflectsControl ne _ actor (LAdvance _) Refl impossible
reflectsControl ne _ actor (LDivert _) Refl impossible
reflectsControl ne _ actor (LLeave _) Refl impossible
reflectsControl ne _ actor (LUnload _) Refl impossible

public export
0 nativeControlPositions : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (kind : Bool) -> (actor : name) ->
  {first, end : SystemState name key value world error} -> Transitions first end -> List Nat
nativeControlPositions ne kind actor NoTransitions = []
nativeControlPositions ne kind actor (MoreTransitions step rest) = if matchesControl ne kind actor (transitionAction step)
  then 0 :: map S (nativeControlPositions ne kind actor rest) else map S (nativeControlPositions ne kind actor rest)

private
0 liftPosition : {i : Nat} -> {sites : List Nat} -> Elem i sites -> Elem (S i) (map S sites)
liftPosition Here = Here
liftPosition (There later) = There (liftPosition later)

private
0 unliftPosition : (sites : List Nat) -> {i : Nat} -> Elem i (map S sites) -> (at : Nat ** (Elem at sites, S at = i))
unliftPosition [] none = void (uninhabited none)
unliftPosition (head :: _) Here = (head ** (Here, Refl))
unliftPosition (_ :: tail) (There later) = case unliftPosition tail later of
  (at ** (there, exact)) => (at ** (There there, exact))

||| Reify a physical control position while retaining the exact ordinal,
||| including when its kind/raw owner label is repeated elsewhere.
export
0 nativeControlAtPosition : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (kind : Bool) -> (actor : name) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> {site : Nat} -> Elem site (nativeControlPositions ne kind actor trace) ->
  (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) trace ** locatedActionOrdinal hit = site)
nativeControlAtPosition ne kind actor NoTransitions none = void (uninhabited none)
nativeControlAtPosition {name} {key} {world} {error} {value} ne kind actor (MoreTransitions {first} step rest) present =
  inspect (matchesControl ne kind actor (transitionAction step)) Refl present
  where
    0 next : {ordinal : Nat} -> Elem ordinal (map S (nativeControlPositions ne kind actor rest)) ->
      (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) (MoreTransitions step rest) ** locatedActionOrdinal hit = ordinal)
    next found = case unliftPosition (nativeControlPositions ne kind actor rest) found of
      (predecessor ** (later, offset)) => case nativeControlAtPosition ne kind actor rest later of
        (MkLocatedActionOccurrence before afterState history picked suffix label split ** exact) =>
          (MkLocatedActionOccurrence before afterState (MoreTransitions step history) picked suffix label (cong (MoreTransitions step) split) **
            trans (cong S exact) offset)

    0 keep : {ordinal : Nat} -> matchesControl ne kind actor (transitionAction step) = True ->
      Elem ordinal (0 :: map S (nativeControlPositions ne kind actor rest)) ->
      (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) (MoreTransitions step rest) ** locatedActionOrdinal hit = ordinal)
    keep same Here = (MkLocatedActionOccurrence first _ NoTransitions step rest (reflectsControl ne kind actor (transitionAction step) same) Refl ** Refl)
    keep _ (There later) = next later

    0 inspect : (seen : Bool) -> matchesControl ne kind actor (transitionAction step) = seen ->
      {ordinal : Nat} -> Elem ordinal (nativeControlPositions ne kind actor (MoreTransitions step rest)) ->
      (hit : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) (MoreTransitions step rest) ** locatedActionOrdinal hit = ordinal)
    inspect True same found = keep same (replace {p = Elem _} (include same) found)
      where
        0 include : matchesControl ne kind actor (transitionAction step) = True ->
          nativeControlPositions ne kind actor (MoreTransitions step rest) = 0 :: map S (nativeControlPositions ne kind actor rest)
        include yes = rewrite yes in Refl
    inspect False same found = next (replace {p = Elem _} (skip same) found)
      where
        0 skip : matchesControl ne kind actor (transitionAction step) = False ->
          nativeControlPositions ne kind actor (MoreTransitions step rest) = map S (nativeControlPositions ne kind actor rest)
        skip no = rewrite no in Refl

export
0 nativeControlPosition : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (kind : Bool) -> (actor : name) -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} ->
  (control : LocatedActionOccurrence (generatedOrchestrationAction name key world error value kind actor) trace) ->
  Elem (locatedActionOrdinal control) (nativeControlPositions ne kind actor trace)
nativeControlPosition {name} {key} {world} {error} {value} ne kind actor
    (MkLocatedActionOccurrence before afterState history step rest label split) =
  replace {p = \run => Elem (transitionCount history) (nativeControlPositions ne kind actor run)} split (fromPrefix history)
  where
    0 fromPrefix : {start : SystemState name key value world error} -> (prior : Transitions start before) ->
      Elem (transitionCount prior) (nativeControlPositions ne kind actor (appendTransitions prior (MoreTransitions step rest)))
    fromPrefix NoTransitions = rewrite label in rewrite acceptsControlSelf {name} {key} {world} {error} {value} ne kind actor in Here
    fromPrefix (MoreTransitions front later) = carry (matchesControl ne kind actor (transitionAction front)) Refl (liftPosition (fromPrefix later))
      where
        0 carry : (seen : Bool) -> matchesControl ne kind actor (transitionAction front) = seen ->
          Elem (S (transitionCount later)) (map S (nativeControlPositions ne kind actor (appendTransitions later (MoreTransitions step rest)))) ->
          Elem (S (transitionCount later)) (nativeControlPositions ne kind actor (appendTransitions (MoreTransitions front later) (MoreTransitions step rest)))
        carry True yes member = rewrite yes in There member
        carry False no member = rewrite no in member

private
packetDec : {name : Type} -> DecEq name => DecEq (Bool, RegistrationGeneration name)
packetDec = %search

public export
thisPacket : {name : Type} -> DecEq name -> Bool -> RegistrationGeneration name -> Bool -> RegistrationGeneration name -> Bool
thisPacket ne kind stamp seen current = case decEq @{packetDec @{ne}} (seen, current) (kind, stamp) of
  Yes _ => True
  No _ => False

public export
0 stampedControlPositions : {name : Type} -> DecEq name -> Bool -> RegistrationGeneration name ->
  List (Nat, Bool, RegistrationGeneration name) -> List Nat
stampedControlPositions ne kind stamp [] = []
stampedControlPositions ne kind stamp ((site, observed, current) :: rest) =
  if thisPacket ne kind stamp observed current then site :: stampedControlPositions ne kind stamp rest
  else stampedControlPositions ne kind stamp rest

private
0 packetHits : {name : Type} -> (ne : DecEq name) -> (kind : Bool) -> (stamp : RegistrationGeneration name) ->
  thisPacket ne kind stamp kind stamp = True
packetHits ne kind stamp with (decEq @{packetDec @{ne}} (kind, stamp) (kind, stamp))
  packetHits ne kind stamp | Yes _ = Refl
  packetHits ne kind stamp | No no = void (no Refl)

export
0 packetReflect : {name : Type} -> (ne : DecEq name) -> (kind, seen : Bool) -> (stamp, current : RegistrationGeneration name) ->
  thisPacket ne kind stamp seen current = True -> (seen, current) = (kind, stamp)
packetReflect ne kind seen stamp current flag with (decEq @{packetDec @{ne}} (seen, current) (kind, stamp))
  packetReflect ne kind seen stamp current flag | Yes exact = exact
  packetReflect ne kind seen stamp current Refl | No _ impossible

private
0 scanSiteIn : {name : Type} -> (ne : DecEq name) -> (kind : Bool) -> (stamp : RegistrationGeneration name) ->
  (rows : List (Nat, Bool, RegistrationGeneration name)) -> {i : Nat} ->
  Elem (i, kind, stamp) rows -> Elem i (stampedControlPositions ne kind stamp rows)
scanSiteIn ne kind stamp ((_, kind, stamp) :: rest) Here = rewrite packetHits ne kind stamp in Here
scanSiteIn ne kind stamp ((site, seen, current) :: rest) (There later) with (thisPacket ne kind stamp seen current)
  scanSiteIn ne kind stamp ((site, seen, current) :: rest) (There later) | False = scanSiteIn ne kind stamp rest later
  scanSiteIn ne kind stamp ((site, seen, current) :: rest) (There later) | True = There (scanSiteIn ne kind stamp rest later)

private
0 scanSiteOut : {name : Type} -> (ne : DecEq name) -> (kind : Bool) -> (stamp : RegistrationGeneration name) ->
  (rows : List (Nat, Bool, RegistrationGeneration name)) -> {i : Nat} ->
  Elem i (stampedControlPositions ne kind stamp rows) -> Elem (i, kind, stamp) rows
scanSiteOut ne kind stamp [] none = void (uninhabited none)
scanSiteOut ne kind stamp ((site, seen, current) :: rest) member with (thisPacket ne kind stamp seen current) proof selected
  scanSiteOut ne kind stamp ((site, seen, current) :: rest) member | False = There (scanSiteOut ne kind stamp rest member)
  scanSiteOut ne kind stamp ((site, seen, current) :: rest) Here | True =
    replace {p = \pair => Elem (site, pair) ((site, seen, current) :: rest)} (packetReflect ne kind seen stamp current selected) Here
  scanSiteOut ne kind stamp ((site, seen, current) :: rest) (There later) | True = There (scanSiteOut ne kind stamp rest later)

private
0 orderStampedSites : {name : Type} -> (ne : DecEq name) -> (kind : Bool) -> (stamp : RegistrationGeneration name) ->
  (rows : List (Nat, Bool, RegistrationGeneration name)) -> {floor : Nat} -> ByOrdinal fst floor rows ->
  ByOrdinal id floor (stampedControlPositions ne kind stamp rows)
orderStampedSites ne kind stamp [] NoOrdinals = NoOrdinals
orderStampedSites ne kind stamp ((site, seen, current) :: rest) (NextOrdinal earlier later) with (thisPacket ne kind stamp seen current)
  orderStampedSites ne kind stamp ((site, seen, current) :: rest) (NextOrdinal earlier later) | True =
    NextOrdinal earlier (orderStampedSites ne kind stamp rest later)
  orderStampedSites ne kind stamp ((site, seen, current) :: rest) (NextOrdinal earlier later) | False =
    weakenFloor (lteSuccRight earlier) (orderStampedSites ne kind stamp rest later)

private
0 shiftSites : {floor : Nat} -> {sites : List Nat} -> ByOrdinal id floor sites -> ByOrdinal id (S floor) (map S sites)
shiftSites NoOrdinals = NoOrdinals
shiftSites (NextOrdinal earlier later) = NextOrdinal (LTESucc earlier) (shiftSites later)

private
0 orderPhysicalSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (kind : Bool) -> (actor : name) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> ByOrdinal id 0 (nativeControlPositions ne kind actor trace)
orderPhysicalSites ne kind actor NoTransitions = NoOrdinals
orderPhysicalSites ne kind actor (MoreTransitions step rest) with (matchesControl ne kind actor (transitionAction step))
  orderPhysicalSites ne kind actor (MoreTransitions step rest) | True = NextOrdinal LTEZero (shiftSites (orderPhysicalSites ne kind actor rest))
  orderPhysicalSites ne kind actor (MoreTransitions step rest) | False = weakenFloor LTEZero (shiftSites (orderPhysicalSites ne kind actor rest))

private
0 readChangedControl : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {left, right : Action name key value world error} -> left = right -> (hit : LocatedActionOccurrence left trace) ->
  (located : LocatedActionOccurrence right trace ** locatedActionOrdinal located = locatedActionOrdinal hit)
readChangedControl Refl hit = (hit ** Refl)

private
0 reflectScannedSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  (kind : Bool) -> (actor : name) -> (stamp : RegistrationGeneration name) -> generationName stamp = actor ->
  {i : Nat} -> Elem (i, kind, stamp) (l3r13ControlRoster ne 0 [] trace) -> Elem i (nativeControlPositions ne kind actor trace)
reflectScannedSite {name} {key} {world} {error} {value} ne trace kind actor stamp owner observed =
  case l3r13ReifyControlPacket ne trace observed of
    (packet ** exact) => case readChangedControl (cong2 (generatedOrchestrationAction name key world error value)
      (cong (\(_, observedKind, _) => observedKind) exact)
      (trans (sym (l3r24EmptyScanStampOwner (generatedScan packet) (generatedActor packet) (generatedCurrent packet) (generatedCurrentExact packet)))
        (trans (cong (\(_, _, observedStamp) => generationName observedStamp) exact) owner))) (generatedOccurrence packet) of
      (actual ** ordinal) => replace {p = \n => Elem n (nativeControlPositions ne kind actor trace)}
        (trans ordinal (cong fst exact)) (nativeControlPosition ne kind actor actual)

private
0 matchOrderForth : {a, b, c, d : Nat} -> a = b -> c = d -> LT a c -> LT b d
matchOrderForth Refl Refl order = order

private
0 matchOrderBack : {a, b, c, d : Nat} -> a = b -> c = d -> LT b d -> LT a c
matchOrderBack Refl Refl order = order

private
0 matchedEqSites : {xs, ys : List Nat} -> MatchedPositions Equal xs ys -> xs = ys
matchedEqSites EndPositions = Refl
matchedEqSites (NextPosition same rest) = cong2 (::) same (matchedEqSites rest)

||| The complete physical per-kind positions of the known child are exactly
||| the positions with its current generation and kind in the native scan.
||| No quotient to a set of action labels is taken: repeated retirements
||| yield distinct physical sites on both sides of this equation.
export
0 knownChildControlSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> AlignedTransitions name key world error value ne ke trace ->
  bindings (registry first) = [] -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (kind : Bool) -> (actor : name) -> {parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component trace) ->
  nativeControlPositions ne kind actor trace = stampedControlPositions ne kind (registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace)
knownChildControlSites ne ke trace aligned empty unique kind actor birth = matchedEqSites
  (orderedPairing {atL = id} {atR = id} Equal matchOrderForth matchOrderBack
    (orderPhysicalSites ne kind actor trace)
    (orderStampedSites ne kind (registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace) (scannedOrdinals ne 0 [] trace))
    forward back)
  where
    0 forward : {x : Nat} -> Elem x (nativeControlPositions ne kind actor trace) ->
      (y : Nat ** (Elem y (stampedControlPositions ne kind (registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace)), x = y))
    forward {x} member = case nativeControlAtPosition ne kind actor trace member of
      (control ** site) => (x ** (replace {p = \n => Elem n (stampedControlPositions ne kind (registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace))}
        site (scanSiteIn ne kind (registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace)
          (controlAtKnownChildBirth ne ke trace aligned empty unique kind actor control birth)), Refl))

    0 back : {y : Nat} -> Elem y (stampedControlPositions ne kind (registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace)) ->
      (x : Nat ** (Elem x (nativeControlPositions ne kind actor trace), x = y))
    back {y} member = (y ** (reflectScannedSite ne trace kind actor (registrationGeneration birth) Refl
      (scanSiteOut ne kind (registrationGeneration birth) (l3r13ControlRoster ne 0 [] trace) member), Refl))
