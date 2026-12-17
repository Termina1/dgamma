module DGamma.CP5CanonicalClassAlphabet

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalControlSites
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalInputRoster
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
birthLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationEvent name key world error value -> (DecodeClass name, Action name key value world error)
birthLabel event = (birthClass (eventChild event), OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event))

public export
controlLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  (Bool, RegistrationGeneration name) -> (DecodeClass name, Action name key value world error)
controlLabel {name} {key} {world} {error} {value} (kind, stamp) =
  (controlClass kind (generationName stamp), generatedOrchestrationAction name key world error value kind (generationName stamp))

public export
0 classedEpisodeWords : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (actors : List name) -> ((actor : name) -> Elem actor actors -> PairedSupportedActivation inputs actor) ->
  List (DecodeClass name, Action name key value world error)
classedEpisodeWords [] physical = []
classedEpisodeWords {inputs} (actor :: rest) physical =
  map (activationClass (renameForward (currentNameBijection (endpointRenaming inputs)) actor),)
    (activationWord (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (componentProgram (activationComponent (physical actor Here)))) ++
  classedEpisodeWords rest (\other, later => physical other (There later))

private
0 yieldLabels : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  (position : Nat) -> (actor : name) -> (program : List stage) ->
  map classedSlot (map (MkGuardSlot (ActivationSlot position) (S position)) (yieldWord actor program)) =
  map (activationClass actor,) (yieldWord {key} {world} {error} {value} actor program)
yieldLabels position actor [] = Refl
yieldLabels position actor (_ :: rest) = cong ((activationClass actor, LAdvance actor) ::) (yieldLabels position actor rest)

private
0 activationLabels : {name, key, world, error : Type} -> {value : key -> Type} -> {stage : Type} ->
  (position : Nat) -> (actor : name) -> (program : List stage) ->
  map classedSlot (map (MkGuardSlot (ActivationSlot position) (S position)) (activationWord actor program)) =
  map (activationClass actor,) (activationWord {key} {world} {error} {value} actor program)
activationLabels position actor [] = Refl
activationLabels position actor (p :: rest) = cong ((activationClass actor, LBegin actor) ::) (yieldLabels position actor (p :: rest))

private
0 mapThroughAppend : {a, b : Type} -> (f : a -> b) -> (xs, ys : List a) -> map f (xs ++ ys) = map f xs ++ map f ys
mapThroughAppend f [] ys = Refl
mapThroughAppend f (head :: tail) ys = cong (f head ::) (mapThroughAppend f tail ys)

private
0 activationClassed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (actors : List name) -> (physical : (actor : name) -> Elem actor actors -> PairedSupportedActivation inputs actor) -> (position : Nat) ->
  map classedSlot (collectActivations actors physical position) = classedEpisodeWords actors physical
activationClassed [] _ _ = Refl
activationClassed {name} {inputs} (actor :: rest) physical position =
  trans (mapThroughAppend classedSlot (map (MkGuardSlot (ActivationSlot position) (S position))
      (activationWord reference (componentProgram (activationComponent (physical actor Here)))))
      (collectActivations rest (\other, later => physical other (There later)) (S position)))
    (cong2 (++) (activationLabels position reference (componentProgram (activationComponent (physical actor Here))))
      (activationClassed rest (\other, later => physical other (There later)) (S position)))
  where
    0 reference : name
    reference = renameForward (currentNameBijection (endpointRenaming inputs)) actor

private
0 rootEntriesClassed : {name, key, world, error : Type} -> {value : key -> Type} ->
  (roots : List (Action name key value world error)) -> map classedSlot (map (MkGuardSlot RootInputSlot 0) roots) = map (rootClass,) roots
rootEntriesClassed [] = Refl
rootEntriesClassed (root :: rest) = cong ((rootClass, root) ::) (rootEntriesClassed rest)

private
0 birthEntriesClassed : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (reference : List name) -> (events : List (RegistrationEvent name key world error value)) ->
  map classedSlot (map (birthEntry ne reference) events) = map birthLabel events
birthEntriesClassed ne reference [] = Refl
birthEntriesClassed ne reference (first :: rest) = cong (birthLabel first ::) (birthEntriesClassed ne reference rest)

private
0 controlEntriesClassed : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (events : List (RegistrationEvent name key world error value)) -> (reference : List name) ->
  (rows : List (Bool, RegistrationGeneration name)) ->
  map classedSlot (map (controlEntry ne events reference) rows) = map (controlLabel {key} {world} {error} {value}) rows
controlEntriesClassed ne events reference [] = Refl
controlEntriesClassed ne events reference ((False, stamp) :: rest) = cong (controlLabel (False, stamp) ::) (controlEntriesClassed ne events reference rest)
controlEntriesClassed ne events reference ((True, stamp) :: rest) = cong (controlLabel (True, stamp) ::) (controlEntriesClassed ne events reference rest)

||| Flat slot IDs read back to four disjoint families of labels. Rank changes
||| their priority, not the action or class obtained by decoding an ID.
export
0 commonAlphabetClassed : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) ->
  map classedSlot (commonGuardSlots ne roster) =
    map (rootClass,) (rootProjection ne right) ++
    map controlLabel (referenceControlRows (retainedControlWord ne (birthStamps (rightChronology (retainedBirthChronologies (orchestrationSlots roster))))
      id (l3r13ControlRoster ne 0 [] right))) ++
    map birthLabel (rightChronology (retainedBirthChronologies (orchestrationSlots roster))) ++
    classedEpisodeWords (orderedSupportNames (rosterSupportOrder (lifecycleSlots roster))) (rosterActivation (lifecycleSlots roster))
commonAlphabetClassed {name} {key} {world} {error} {value} ne {right} {inputs} (MkCommonGuardRoster orchestration activation) =
  trans (mapThroughAppend classedSlot roots (controls ++ births ++ episodes))
    (cong2 (++) (rootEntriesClassed (rootProjection ne right))
      (trans (mapThroughAppend classedSlot controls (births ++ episodes))
        (cong2 (++) (controlEntriesClassed ne events reference controlRows)
          (trans (mapThroughAppend classedSlot births episodes)
            (cong2 (++) (birthEntriesClassed ne reference events) (activationClassed support (rosterActivation activation) 0))))))
  where
    0 events : List (RegistrationEvent name key world error value)
    events = rightChronology (retainedBirthChronologies orchestration)
    0 support : List name
    support = orderedSupportNames (rosterSupportOrder activation)
    0 reference : List name
    reference = map (renameForward (currentNameBijection (endpointRenaming inputs))) support
    0 controlRows : List (Bool, RegistrationGeneration name)
    controlRows = referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] right))
    0 roots : List (GuardSlot name key world error value)
    roots = map (MkGuardSlot RootInputSlot 0) (rootProjection ne right)
    0 controls : List (GuardSlot name key world error value)
    controls = map (controlEntry ne events reference) controlRows
    0 births : List (GuardSlot name key world error value)
    births = map (birthEntry ne reference) events
    0 episodes : List (GuardSlot name key world error value)
    episodes = collectActivations support (rosterActivation activation) 0

private
0 retainedEventsByOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ordinal : Nat} -> {index, finalIndex : RegistrationIndexState name} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne ordinal index trace finalIndex events -> ByOrdinal (generationBirthOrdinal . eventChildGeneration) ordinal events
retainedEventsByOrdinal O20ActivationScanEnd = NoOrdinals
retainedEventsByOrdinal (O20ActivationScanOrdinary _ _ _ _ _ rest) = weakenFloor (lteSuccRight reflexive) (retainedEventsByOrdinal rest)
retainedEventsByOrdinal (O20ActivationScanDeleted _ _ _ _ rest) = weakenFloor (lteSuccRight reflexive) (retainedEventsByOrdinal rest)
retainedEventsByOrdinal {index = MkRegistrationIndexState _ _ _ _} (O20ActivationScanRetained _ _ _ _ rest) = NextOrdinal reflexive (retainedEventsByOrdinal rest)

export
0 eventStampOwnsChild : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {index : RegistrationIndexState name} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> generationName (eventChildGeneration event) = eventChild event
eventStampOwnsChild scan event member = case retainedAtNativeBirth (l3r22LocateRetainedCut scan event member) of
  (_ ** exact) => cong generationName (sym exact)

private
0 oneActorBirthStamp : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> UniqueRawNameInsertions name key world error value ne ke trace ->
  {x, y, p, q : name} -> {c, d : Component key value world error} ->
  (left : LocatedGeneratedRegistration x p c trace) -> (right : LocatedGeneratedRegistration y q d trace) ->
  x = y -> registrationGeneration left = registrationGeneration right
oneActorBirthStamp unique {x} {p} {q} {c} {d} left right Refl = cong (MkRegistrationGeneration x)
  (uniqueInsertionPosition unique x (ChildOf p) (ChildOf q) c d
    (generatedRegistrationActionOccurrence left) (generatedRegistrationActionOccurrence right))

private
0 sameNamedEventStamp : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {index : RegistrationIndexState name} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events -> eventChild x = eventChild y ->
  eventChildGeneration x = eventChildGeneration y
sameNamedEventStamp scanned unique x y px py same =
  case retainedAtNativeBirth (l3r22LocateRetainedCut scanned x px) of
    (left ** sx) => case retainedAtNativeBirth (l3r22LocateRetainedCut scanned y py) of
      (right ** sy) => trans (sym sx) (trans (oneActorBirthStamp unique left right same) sy)

||| The reference namespace has at most one retained generation per raw
||| child owner. The physical ordinals also distinguish event list positions.
export
0 sameNamedRetainedEvent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {index : RegistrationIndexState name} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events -> eventChild x = eventChild y -> x = y
sameNamedRetainedEvent scanned unique x y px py same = ordinalIdentifiesRow (retainedEventsByOrdinal scanned) px py
  (cong generationBirthOrdinal (sameNamedEventStamp scanned unique x y px py same))

export
0 retainedRawStampUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {index : RegistrationIndexState name} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (left, right : RegistrationGeneration name) -> Elem left (birthStamps events) -> Elem right (birthStamps events) ->
  generationName left = generationName right -> left = right
retainedRawStampUnique {events} scanned unique left right inL inR raw = case stampAtEvent events inL of
  (x ** (px, sx)) => case stampAtEvent events inR of
    (y ** (py, sy)) => trans (sym sx) (trans (sameNamedEventStamp scanned unique x y px py
      (trans (sym (eventStampOwnsChild scanned x px)) (trans (cong generationName sx)
        (trans raw (trans (sym (cong generationName sy)) (eventStampOwnsChild scanned y py)))))) sy)

export
0 absentBirthAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (events : List (RegistrationEvent name key world error value)) ->
  ((other : RegistrationEvent name key world error value) -> Elem other events -> Not (eventChild other = actor)) ->
  classWord (classEquality @{ne}) fst (birthClass actor) (map birthLabel events) = []
absentBirthAlphabet ne actor [] _ = Refl
absentBirthAlphabet ne actor (head :: rest) outside = rewrite classExcluded ne fst (birthClass actor) (birthLabel head)
  (\same => outside head Here (justInjective (cong snd same))) in
  absentBirthAlphabet ne actor rest (\other, later => outside other (There later))

private
0 selectedBirthAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (events : List (RegistrationEvent name key world error value)) -> {floor : Nat} ->
  ByOrdinal (generationBirthOrdinal . eventChildGeneration) floor events ->
  ((x, y : RegistrationEvent name key world error value) -> Elem x events -> Elem y events -> eventChild x = eventChild y -> x = y) ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  classWord (classEquality @{ne}) fst (birthClass (eventChild event)) (map birthLabel events) = [birthLabel event]
selectedBirthAlphabet ne [] NoOrdinals unique event none = void (uninhabited none)
selectedBirthAlphabet {name} {key} {world} {error} {value} ne (head :: rest) (NextOrdinal _ later) unique event member =
  case split member of
    Left first => replace {p = \x => classWord (classEquality @{ne}) fst (birthClass (eventChild x)) (map birthLabel (head :: rest)) = [birthLabel x]}
      (sym first) (rewrite classIncluded ne fst (birthClass (eventChild head)) (birthLabel head) Refl in
        cong (birthLabel head ::) (absentBirthAlphabet ne (eventChild head) rest notAgain))
    Right next => rewrite classExcluded ne fst (birthClass (eventChild event)) (birthLabel head) (notHere next) in
      selectedBirthAlphabet ne rest later (\x, y, px, py => unique x y (There px) (There py)) event next
  where
    0 split : {item : RegistrationEvent name key world error value} -> Elem item (head :: rest) -> Either (item = head) (Elem item rest)
    split Here = Left Refl
    split (There next) = Right next

    0 notAgain : (other : RegistrationEvent name key world error value) -> Elem other rest -> Not (eventChild other = eventChild head)
    notAgain other present same = succNotLTEpred (replace {p = LTE (S (generationBirthOrdinal (eventChildGeneration head)))}
      (cong (generationBirthOrdinal . eventChildGeneration) (unique other head (There present) Here same)) (ordinalBound later present))

    0 notHere : Elem event rest -> Not (birthClass (eventChild head) = birthClass (eventChild event))
    notHere present same = notAgain event present (sym (justInjective (cong snd same)))

export
0 retainedBirthAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {index : RegistrationIndexState name} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  classWord (classEquality @{ne}) fst (birthClass (eventChild event)) (map birthLabel events) = [birthLabel event]
retainedBirthAlphabet ne {events} scanned unique = selectedBirthAlphabet ne events (retainedEventsByOrdinal scanned) (sameNamedRetainedEvent scanned unique)

private
0 pairControlFromClass : {name : Type} -> {kind, seen : Bool} -> {a, b : RegistrationGeneration name} ->
  (generationName a = generationName b -> a = b) -> controlClass seen (generationName a) = controlClass kind (generationName b) -> (seen, a) = (kind, b)
pairControlFromClass {seen = False} {kind = False} same exact = cong (False,) (same (justInjective (cong snd exact)))
pairControlFromClass {seen = True} {kind = True} same exact = cong (True,) (same (justInjective (cong snd exact)))
pairControlFromClass {seen = True} {kind = False} same exact = void (bad (cong fst exact))
  where
    0 bad : Not (the Nat 3 = 2)
    bad Refl impossible
pairControlFromClass {seen = False} {kind = True} same exact = void (bad (cong fst exact))
  where
    0 bad : Not (the Nat 2 = 3)
    bad Refl impossible

private
0 projectedControlAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (kind : Bool) -> (stamp : RegistrationGeneration name) ->
  (rows : List (Bool, RegistrationGeneration name)) ->
  ((other : (Bool, RegistrationGeneration name)) -> Elem other rows -> generationName (snd other) = generationName stamp -> snd other = stamp) ->
  classWord (classEquality @{ne}) fst (controlClass kind (generationName stamp)) (map (controlLabel {key} {world} {error} {value}) rows) =
  replicate (countControl ne kind stamp rows) (controlLabel {key} {world} {error} {value} (kind, stamp))
projectedControlAlphabet ne kind stamp [] _ = Refl
projectedControlAlphabet {name} {key} {world} {error} {value} ne kind stamp ((seen, current) :: rest) rawUnique =
  decide (thisPacket ne kind stamp seen current) Refl
  where
    0 later : classWord (classEquality @{ne}) fst (controlClass kind (generationName stamp)) (map (controlLabel {key} {world} {error} {value}) rest) =
      replicate (countControl ne kind stamp rest) (controlLabel {key} {world} {error} {value} (kind, stamp))
    later = projectedControlAlphabet ne kind stamp rest (\other, member => rawUnique other (There member))

    0 excluded : thisPacket ne kind stamp seen current = False -> Not (controlClass seen (generationName current) = controlClass kind (generationName stamp))
    excluded no same = clash (pairControlFromClass (rawUnique (seen, current) Here) same) no
      where
        0 clash : (seen, current) = (kind, stamp) -> thisPacket ne kind stamp seen current = False -> Void
        clash both notIt = absurd (trans (sym (replace {p = \(k,g) => thisPacket ne kind stamp k g = False} both notIt))
          (packetHits ne kind stamp))

    0 decide : (same : Bool) -> thisPacket ne kind stamp seen current = same ->
      classWord (classEquality @{ne}) fst (controlClass kind (generationName stamp))
        (map (controlLabel {key} {world} {error} {value}) ((seen, current) :: rest)) =
      replicate (countControl ne kind stamp ((seen, current) :: rest)) (controlLabel {key} {world} {error} {value} (kind, stamp))
    decide False no = rewrite classExcluded ne fst (controlClass kind (generationName stamp))
        (controlLabel {key} {world} {error} {value} (seen, current)) (excluded no) in rewrite no in later
    decide True yes = rewrite classIncluded ne fst (controlClass kind (generationName stamp))
        (controlLabel {key} {world} {error} {value} (seen, current))
          (cong (fst . controlLabel {key} {world} {error} {value}) (packetReflect ne kind seen stamp current yes)) in
      rewrite yes in cong2 (::) (cong (controlLabel {key} {world} {error} {value}) (packetReflect ne kind seen stamp current yes)) later

private
0 controlOwnerClass : {name : Type} -> (kind : Bool) -> (actor : name) -> snd (controlClass kind actor) = Just actor
controlOwnerClass False actor = Refl
controlOwnerClass True actor = Refl

export
0 retainedControlAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {index : RegistrationIndexState name} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> (kind : Bool) ->
  classWord (classEquality @{ne}) fst (controlClass kind (generationName (eventChildGeneration event)))
    (map (controlLabel {key} {world} {error} {value}) (referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] trace)))) =
  replicate (countControl ne kind (eventChildGeneration event)
      (referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] trace))))
    (controlLabel {key} {world} {error} {value} (kind, eventChildGeneration event))
retainedControlAlphabet {name} {key} {world} {error} {value} ne {trace} {events} scanned unique event member kind =
  projectedControlAlphabet ne kind (eventChildGeneration event) (referenceControlRows observed) compare
  where
    0 observed : List (Bool, RegistrationGeneration name)
    observed = retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] trace)
    0 compare : (other : (Bool, RegistrationGeneration name)) -> Elem other (referenceControlRows observed) ->
      generationName (snd other) = generationName (eventChildGeneration event) -> snd other = eventChildGeneration event
    compare other indexed = retainedRawStampUnique scanned unique (snd other) (eventChildGeneration event)
      (retainedControlStampListed ne (birthStamps events) (l3r13ControlRoster ne 0 [] trace) (referenceControlSource observed indexed)) (stampOccurs member)

export
0 absentControlAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {index : RegistrationIndexState name} -> {first, end : SystemState name key value world error} ->
  {trace : Transitions first end} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events ->
  (kind : Bool) -> (actor : name) ->
  ((other : RegistrationEvent name key world error value) -> Elem other events -> Not (eventChild other = actor)) ->
  classWord (classEquality @{ne}) fst (controlClass kind actor)
    (map (controlLabel {key} {world} {error} {value}) (referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] trace)))) = []
absentControlAlphabet {name} {key} {world} {error} {value} ne {trace} {events} scanned kind actor absent =
  skipAll (referenceControlRows observed) id
  where
    0 observed : List (Bool, RegistrationGeneration name)
    observed = retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] trace)

    0 invalid : (seen : Bool) -> (stamp : RegistrationGeneration name) -> Elem (seen, stamp) (referenceControlRows observed) ->
      Not (controlClass seen (generationName stamp) = controlClass kind actor)
    invalid seen stamp canonical exact = case stampAtEvent events
        (retainedControlStampListed ne (birthStamps events) (l3r13ControlRoster ne 0 [] trace) (referenceControlSource observed canonical)) of
      (event ** (appears, stamped)) => absent event appears
        (trans (sym (eventStampOwnsChild scanned event appears)) (trans (cong generationName stamped)
          (justInjective (trans (sym (controlOwnerClass seen (generationName stamp))) (trans (cong snd exact) (controlOwnerClass kind actor))))))

    0 skipAll : (rows : List (Bool, RegistrationGeneration name)) ->
      ({entry : (Bool, RegistrationGeneration name)} -> Elem entry rows -> Elem entry (referenceControlRows observed)) ->
      classWord (classEquality @{ne}) fst (controlClass kind actor) (map (controlLabel {key} {world} {error} {value}) rows) = []
    skipAll [] _ = Refl
    skipAll ((seen, stamp) :: rest) cover = rewrite classExcluded ne fst (controlClass kind actor)
      (controlLabel {key} {world} {error} {value} (seen, stamp)) (invalid seen stamp (cover Here)) in
      skipAll rest (\later => cover (There later))

export
0 appendClassWord : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (group : g) -> (earlier, later : List a) ->
  classWord eq classify group (earlier ++ later) = classWord eq classify group earlier ++ classWord eq classify group later
appendClassWord eq classify group [] later = Refl
appendClassWord eq classify group (head :: tail) later with (classMember eq classify group head)
  appendClassWord eq classify group (head :: tail) later | False = appendClassWord eq classify group tail later
  appendClassWord eq classify group (head :: tail) later | True = cong (head ::) (appendClassWord eq classify group tail later)

export
0 homogeneousClassAll : {name, a : Type} -> (ne : DecEq name) -> (group : DecodeClass name) -> (labels : List a) ->
  classWord (classEquality @{ne}) fst group (map (group,) labels) = map (group,) labels
homogeneousClassAll ne group [] = Refl
homogeneousClassAll ne group (label :: rest) = rewrite classIncluded ne fst group (group, label) Refl in
  cong ((group, label) ::) (homogeneousClassAll ne group rest)

export
0 homogeneousClassNone : {name, a : Type} -> (ne : DecEq name) -> (group, actual : DecodeClass name) ->
  (labels : List a) -> Not (actual = group) -> classWord (classEquality @{ne}) fst group (map (actual,) labels) = []
homogeneousClassNone ne group actual [] _ = Refl
homogeneousClassNone ne group actual (label :: rest) distinct = rewrite classExcluded ne fst group (actual, label) distinct in
  homogeneousClassNone ne group actual rest distinct

export
0 skipBirthAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (group : DecodeClass name) -> (events : List (RegistrationEvent name key world error value)) ->
  ((child : name) -> Not (birthClass child = group)) -> classWord (classEquality @{ne}) fst group (map birthLabel events) = []
skipBirthAlphabet ne group [] _ = Refl
skipBirthAlphabet ne group (head :: rest) skips = rewrite classExcluded ne fst group (birthLabel head) (skips (eventChild head)) in
  skipBirthAlphabet ne group rest skips

export
0 skipControlAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (group : DecodeClass name) -> (rows : List (Bool, RegistrationGeneration name)) ->
  ((kind : Bool) -> (child : name) -> Not (controlClass kind child = group)) ->
  classWord (classEquality @{ne}) fst group (map (controlLabel {key} {world} {error} {value}) rows) = []
skipControlAlphabet ne group [] _ = Refl
skipControlAlphabet {key} {world} {error} {value} ne group ((kind, stamp) :: rest) skips =
  rewrite classExcluded ne fst group (controlLabel {key} {world} {error} {value} (kind, stamp)) (skips kind (generationName stamp)) in
  skipControlAlphabet ne group rest skips

export
0 skipEpisodeAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (group : DecodeClass name) -> (actors : List name) -> (physical : (actor : name) -> Elem actor actors -> PairedSupportedActivation inputs actor) ->
  ((actor : name) -> Elem actor actors -> Not (activationClass (renameForward (currentNameBijection (endpointRenaming inputs)) actor) = group)) ->
  classWord (classEquality @{ne}) fst group (classedEpisodeWords actors physical) = []
skipEpisodeAlphabet ne group [] _ _ = Refl
skipEpisodeAlphabet {name} {key} {world} {error} {value} ne {inputs} group (head :: rest) physical skips =
  trans (appendClassWord (classEquality @{ne}) fst group block (classedEpisodeWords rest (\other, later => physical other (There later))))
    (trans (cong (\remaining => remaining ++ classWord (classEquality @{ne}) fst group (classedEpisodeWords rest (\other, later => physical other (There later))))
      (homogeneousClassNone ne group (activationClass reference) labels (skips head Here)))
      (skipEpisodeAlphabet ne group rest (\other, later => physical other (There later)) (\other, later => skips other (There later))))
  where
    0 reference : name
    reference = renameForward (currentNameBijection (endpointRenaming inputs)) head
    0 labels : List (Action name key value world error)
    labels = activationWord reference (componentProgram (activationComponent (physical head Here)))
    0 block : List (DecodeClass name, Action name key value world error)
    block = map (activationClass reference,) labels

private
0 forwardClassInjective : {name : Type} -> (mapping : NameBijection name) -> {a, b : name} ->
  activationClass (renameForward mapping a) = activationClass (renameForward mapping b) -> a = b
forwardClassInjective mapping {a} {b} same = trans (sym (renameLeftInverse mapping a))
  (trans (cong (renameBackward mapping) (justInjective (cong snd same))) (renameLeftInverse mapping b))

export
0 episodeAlphabetAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (actors : List name) -> UniqueKeys actors -> (physical : (actor : name) -> Elem actor actors -> PairedSupportedActivation inputs actor) ->
  (actor : name) -> (present : Elem actor actors) ->
  classWord (classEquality @{ne}) fst (activationClass (renameForward (currentNameBijection (endpointRenaming inputs)) actor))
    (classedEpisodeWords actors physical) = map (activationClass (renameForward (currentNameBijection (endpointRenaming inputs)) actor),)
      (activationWord (renameForward (currentNameBijection (endpointRenaming inputs)) actor) (componentProgram (activationComponent (physical actor present))))
episodeAlphabetAt {name} {key} {world} {error} {value} ne {inputs} (actor :: rest) (UniqueCons fresh remaining) physical _ Here =
  trans (appendClassWord (classEquality @{ne}) fst target block tailWords)
    (trans (cong2 (++) (homogeneousClassAll ne target labels)
      (skipEpisodeAlphabet ne target rest (\other, later => physical other (There later))
        (\other, later, same => fresh (replace {p = \n => Elem n rest} (forwardClassInjective mapping same) later))))
      (appendNilRightNeutral block))
  where
    0 mapping : NameBijection name
    mapping = currentNameBijection (endpointRenaming inputs)
    0 target : DecodeClass name
    target = activationClass (renameForward mapping actor)
    0 labels : List (Action name key value world error)
    labels = activationWord (renameForward mapping actor) (componentProgram (activationComponent (physical actor Here)))
    0 block : List (DecodeClass name, Action name key value world error)
    block = map (target,) labels
    0 tailWords : List (DecodeClass name, Action name key value world error)
    tailWords = classedEpisodeWords rest (\other, later => physical other (There later))
episodeAlphabetAt {name} {key} {world} {error} {value} ne {inputs} (head :: rest) (UniqueCons fresh remaining) physical actor (There later) =
  trans (appendClassWord (classEquality @{ne}) fst target block tailWords)
    (trans (cong2 (++) (homogeneousClassNone ne target (activationClass (renameForward mapping head)) labels
      (\same => fresh (replace {p = \n => Elem n rest} (sym (forwardClassInjective mapping same)) later)))
      (episodeAlphabetAt ne rest remaining (\other, there => physical other (There there)) actor later)) Refl)
  where
    0 mapping : NameBijection name
    mapping = currentNameBijection (endpointRenaming inputs)
    0 target : DecodeClass name
    target = activationClass (renameForward mapping actor)
    0 labels : List (Action name key value world error)
    labels = activationWord (renameForward mapping head) (componentProgram (activationComponent (physical head Here)))
    0 block : List (DecodeClass name, Action name key value world error)
    block = map (activationClass (renameForward mapping head),) labels
    0 tailWords : List (DecodeClass name, Action name key value world error)
    tailWords = classedEpisodeWords rest (\other, there => physical other (There there))
