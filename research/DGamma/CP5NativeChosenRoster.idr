module DGamma.CP5NativeChosenRoster

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalDecodeReduced
import DGamma.CP5CanonicalDecodedChronology
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalReducedCatalogue
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5CanonicalSelectedMetadata
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5NativeCandidateChronology
import DGamma.CP5NativeCandidateEndpoint
import DGamma.CP5NativeCandidateInputs
import DGamma.CP5NativeChosenEndpoints
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5NativeCandidatePositions
import DGamma.CP5NativeCandidateRegistrations
import DGamma.CP5NativeCandidateRootWord
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5UniqueRawNameDeletion
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

private
0 splitAtAppend : {a : Type} -> {x : a} -> (xs : List a) -> {ys : List a} -> Elem x (xs ++ ys) -> Either (Elem x xs) (Elem x ys)
splitAtAppend [] member = Right member
splitAtAppend (_ :: _) Here = Left Here
splitAtAppend (_ :: rest) (There later) = case splitAtAppend rest later of
  Left found => Left (There found)
  Right end => Right end

private
0 fromMap : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> {y : b} -> Elem y (map f xs) ->
  (x : a ** (Elem x xs, f x = y))
fromMap f (_ :: _) Here = (_ ** (Here, Refl))
fromMap f (_ :: rest) (There later) = case fromMap f rest later of
  (x ** (member, exact)) => (x ** (There member, exact))

private
0 rootWordChildImpossible :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {initial, end : SystemState name key value world error} -> (word : Transitions initial end) ->
  (child, parent : name) -> (component : Component key value world error) ->
  Not (Elem (OInsert child (ChildOf parent) component) (rootProjection ne word))
rootWordChildImpossible ne NoTransitions child parent component none = void (uninhabited none)
rootWordChildImpossible {name} {key} {world} {error} {value} ne (MoreTransitions {first} step rest) child parent component member with (rootCommand ne first (transitionAction step)) proof known
  rootWordChildImpossible ne (MoreTransitions {first} step rest) child parent component member | True = atHead (transitionAction step) Refl member
    where
      0 atHead : (action : Action name key value world error) -> transitionAction step = action ->
        Elem (OInsert child (ChildOf parent) component) (action :: rootProjection ne rest) -> Void
      atHead _ exact Here = absurd (trans (sym known) (cong (rootCommand ne first) exact))
      atHead _ exact (There later) = rootWordChildImpossible ne rest child parent component later
  rootWordChildImpossible ne (MoreTransitions step rest) child parent component later | False = rootWordChildImpossible ne rest child parent component later

private
0 childNotControlSlot :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (births : List (RegistrationEvent name key world error value)) -> (owners : List name) ->
  (row : (Bool, RegistrationGeneration name)) -> (child, parent : name) -> (component : Component key value world error) ->
  Not (slotAction (controlEntry ne births owners row) = OInsert child (ChildOf parent) component)
childNotControlSlot ne births owners (False, stamp) child parent component exact = case exact of Refl impossible
childNotControlSlot ne births owners (True, stamp) child parent component exact = case exact of Refl impossible

private
0 yieldOnlyLifecycle :
  {name, key, world, error, stage : Type} -> {value : key -> Type} -> (actor : name) ->
  (program : List stage) -> (action : Action name key value world error) -> Elem action (yieldWord actor program) -> isLifecycleAction action = True
yieldOnlyLifecycle actor [] action absent = void (uninhabited absent)
yieldOnlyLifecycle actor (stage :: rest) _ Here = Refl
yieldOnlyLifecycle actor (stage :: rest) action (There tail) = yieldOnlyLifecycle actor rest action tail

private
0 activationOnlyLifecycle :
  {name, key, world, error, stage : Type} -> {value : key -> Type} -> (actor : name) ->
  (program : List stage) -> (action : Action name key value world error) -> Elem action (activationWord actor program) -> isLifecycleAction action = True
activationOnlyLifecycle {name} {key} {world} {error} {value} actor [] action member = inspect member
  where
    0 single : {act : Action name key value world error} -> (only : Action name key value world error) ->
      isLifecycleAction only = True -> Elem act [only] -> isLifecycleAction act = True
    single only active Here = active
    single only active (There none) = void (uninhabited none)

    0 inspect : {act : Action name key value world error} -> Elem act [LBegin actor, LAdvance actor] -> isLifecycleAction act = True
    inspect Here = Refl
    inspect (There later) = single (LAdvance actor) Refl later
activationOnlyLifecycle actor (head :: rest) _ Here = Refl
activationOnlyLifecycle actor (head :: rest) action (There later) = yieldOnlyLifecycle actor (head :: rest) action later

private
0 noBirthInEpisodes :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (actors : List name) -> (rows : (actor : name) -> Elem actor actors -> PairedSupportedActivation inputs actor) ->
  (position : Nat) -> (slot : GuardSlot name key world error value) -> Elem slot (collectActivations actors rows position) ->
  (child, parent : name) -> (component : Component key value world error) -> Not (slotAction slot = OInsert child (ChildOf parent) component)
noBirthInEpisodes [] rows position slot none child parent component _ = void (uninhabited none)
noBirthInEpisodes {name} {key} {world} {error} {value} {inputs} (actor :: rest) rows position slot member child parent component label =
  case splitAtAppend firstPart member of
    Right later => noBirthInEpisodes rest (\who, there => rows who (There there)) (S position) slot later child parent component label
    Left inside => case fromMap (MkGuardSlot (ActivationSlot position) (S position)) commands inside of
      (action ** (inWord, exact)) => absurd (trans (sym (activationOnlyLifecycle owner program action inWord))
        (cong isLifecycleAction (trans (cong slotAction exact) label)))
  where
    0 owner : name
    owner = renameForward (currentNameBijection (endpointRenaming inputs)) actor

    0 program : List (StepEffect key value world error
      (dependencies (componentDependencies (activationComponent (rows actor Here))))
      (componentProvisions (activationComponent (rows actor Here))))
    program = componentProgram (activationComponent (rows actor Here))

    0 commands : List (Action name key value world error)
    commands = activationWord owner program

    0 firstPart : List (GuardSlot name key world error value)
    firstPart = map (MkGuardSlot (ActivationSlot position) (S position)) commands

private
0 childActionFields : {name, key, world, error : Type} -> {value : key -> Type} ->
  {actor, child, parent, owner : name} -> {a, b : Component key value world error} ->
  the (Action name key value world error) (OInsert actor (ChildOf parent) a) = OInsert child (ChildOf owner) b ->
  (actor = child, parent = owner, a = b)
childActionFields Refl = (Refl, Refl, Refl)

private
0 childInRoster :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} -> (roster : CommonGuardRoster inputs) ->
  (slot : GuardSlot name key world error value) -> Elem slot (commonGuardSlots ne roster) ->
  (child, parent : name) -> (component : Component key value world error) -> slotAction slot = OInsert child (ChildOf parent) component ->
  (row : RegistrationEvent name key world error value **
    (Elem row (rightChronology (retainedBirthChronologies (orchestrationSlots roster))), eventChild row = child, eventParent row = parent,
     slotRole slot = RegistrationSlot parent (generationBirthOrdinal (eventChildGeneration row))))
childInRoster {name} {key} {world} {error} {value} ne {right} {inputs} (MkCommonGuardRoster orchestration activation)
    slot member child parent component label = case splitAtAppend rootSlots member of
  Left inRoots => case fromMap (MkGuardSlot RootInputSlot 0) (rootProjection ne right) inRoots of
    (root ** (found, exact)) => void (rootWordChildImpossible ne right child parent component
      (replace {p = \act => Elem act (rootProjection ne right)} (trans (cong slotAction exact) label) found))
  Right notRoot => case splitAtAppend controlSlots notRoot of
    Left inControls => case fromMap (controlEntry ne births reference) controls inControls of
      (row ** (_, exact)) => void (childNotControlSlot ne births reference row child parent component (trans (cong slotAction exact) label))
    Right notControl => case splitAtAppend birthSlots notControl of
      Left inBirths => case fromMap (birthEntry ne reference) births inBirths of
        (row ** (found, exact)) => case childActionFields (trans (cong slotAction exact) label) of
          (actorExact, parentExact, _) => (row ** (found, actorExact, parentExact,
            trans (sym (cong slotRole exact)) (cong (\owner => RegistrationSlot owner (generationBirthOrdinal (eventChildGeneration row))) parentExact)))
      Right inEpisodes => void (noBirthInEpisodes support (rosterActivation activation) 0 slot inEpisodes child parent component label)
  where
    0 births : List (RegistrationEvent name key world error value)
    births = rightChronology (retainedBirthChronologies orchestration)

    0 support : List name
    support = orderedSupportNames (rosterSupportOrder activation)

    0 reference : List name
    reference = map (renameForward (currentNameBijection (endpointRenaming inputs))) support

    0 controls : List (Bool, RegistrationGeneration name)
    controls = referenceControlRows (retainedControlWord ne (birthStamps births) id (l3r13ControlRoster ne 0 [] right))

    0 rootSlots : List (GuardSlot name key world error value)
    rootSlots = map (MkGuardSlot RootInputSlot 0) (rootProjection ne right)

    0 controlSlots : List (GuardSlot name key world error value)
    controlSlots = map (controlEntry ne births reference) controls

    0 birthSlots : List (GuardSlot name key world error value)
    birthSlots = map (birthEntry ne reference) births

private
0 sameNameSelf : {name : Type} -> (ne : DecEq name) -> (actor : name) -> sameName ne actor actor = True
sameNameSelf ne actor with (decEq @{ne} actor actor)
  sameNameSelf ne actor | Yes _ = Refl
  sameNameSelf ne actor | No apart = void (apart Refl)

private
0 siblingRosterEdge :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (slots : List (GuardSlot name key world error value)) -> (x, y : Nat) ->
  (a, b : GuardSlot name key world error value) -> slotAt slots x = Just a -> slotAt slots y = Just b ->
  (parent : name) -> (before, afterState : Nat) -> slotRole a = RegistrationSlot parent before -> slotRole b = RegistrationSlot parent afterState ->
  LT before afterState -> guardRosterEdge ne slots x y = True
siblingRosterEdge ne slots x y a b readA readB parent before afterState roleA roleB earlier =
  rewrite readA in rewrite readB in rewrite roleA in rewrite roleB in rewrite sameNameSelf ne parent in rewrite LteIslte (S before) afterState earlier in
  outer (lt x y) (birthScope ne (slotAction a) (slotAction b))
  where
    0 outer : (root, scope : Bool) -> (root && False) || (scope || True) = True
    outer False False = Refl
    outer False True = Refl
    outer True False = Refl
    outer True True = Refl

private
0 compareDifferentPositions : (a, b : Nat) -> Not (a = b) -> Either (LT a b) (LT b a)
compareDifferentPositions a b apart = case isLT a b of
  Yes earlier => Left earlier
  No notEarlier => case isLT b a of
    Yes later => Right later
    No notLater => void (apart (antisymmetric (notLTImpliesGTE notLater) (notLTImpliesGTE notEarlier)))

private
0 sameActorReadSameID :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) -> CanonicalWord ne ke (map label ids) tape ->
  UniqueRawNameInsertions name key world error value ne ke tape ->
  (x, y : Nat) -> Elem x ids -> Elem y ids -> (actor, parent : name) -> (a, b : Component key value world error) ->
  label x = OInsert actor (ChildOf parent) a -> label y = OInsert actor (ChildOf parent) b -> x = y
sameActorReadSameID label ids word unique x y hasX hasY actor parent a b exactX exactY =
  case nativeOccurrenceAtID label ids word hasX exactX of
    (birthX ** idX) => case nativeOccurrenceAtID label ids word hasY exactY of
      (birthY ** idY) => justInjective (trans (sym idX) (trans (cong (idAtSite ids)
        (uniqueInsertionPosition unique actor (ChildOf parent) (ChildOf parent) a b birthX birthY)) idY))

||| The actual common alphabet compares every pair of distinct sibling
||| birth slots. These edges use the physical original birth ordinals in
||| the registration roles. A decoded native source supplies raw-name
||| uniqueness; no equation between its endpoint and the candidate is used.
export
0 commonBirthSlotsComparable :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> {ke : DecEq key} ->
  {initial, endL, endR, sourceEnd : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  {source : Transitions initial sourceEnd} ->
  (roster : CommonGuardRoster inputs) -> (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  commonGuardSlots ne roster = first :: rest ->
  (ids : List Nat) -> Reorders (numberSlots 0 (length (first :: rest))) ids ->
  CanonicalWord ne ke (map (slotLabel first rest) ids) source -> UniqueRawNameInsertions name key world error value ne ke source ->
  BirthIDComparability (guardRosterEdge ne (first :: rest)) (slotLabel first rest) ids
commonBirthSlotsComparable {name} {key} {world} {error} {value} ne roster first rest slotsExact ids reordered word unique
    x y inX inY apart childX childY parent componentX componentY exactX exactY =
  case atSlot x inX childX componentX exactX of
    (slotX ** rowX ** (atX, inRowsX, rawX, parentX, roleX)) => case atSlot y inY childY componentY exactY of
      (slotY ** rowY ** (atY, inRowsY, rawY, parentY, roleY)) =>
        case compareDifferentPositions (birthSite rowX) (birthSite rowY) (distinctRows rowX rowY inRowsX inRowsY rawX rawY) of
          Left earlier => Left (siblingRosterEdge ne (first :: rest) x y slotX slotY atX atY parent (birthSite rowX) (birthSite rowY) roleX roleY earlier)
          Right later => Right (siblingRosterEdge ne (first :: rest) y x slotY slotX atY atX parent (birthSite rowY) (birthSite rowX) roleY roleX later)
  where
    0 sourceRows : List (RegistrationEvent name key world error value)
    sourceRows = rightChronology (retainedBirthChronologies (orchestrationSlots roster))

    0 atSlot : (id : Nat) -> Elem id ids -> (child : name) -> (component : Component key value world error) ->
      slotLabel first rest id = OInsert child (ChildOf parent) component ->
      (slot : GuardSlot name key world error value ** row : RegistrationEvent name key world error value **
        (slotAt (first :: rest) id = Just slot, Elem row sourceRows, eventChild row = child, eventParent row = parent,
         slotRole slot = RegistrationSlot parent (birthSite row)))
    atSlot id found child component label = case readNumberedSlot (first :: rest) id (snd (reordersSameVertices reordered id) found) of
      (slot ** (inside, at)) => case childInRoster ne roster slot (replace {p = Elem slot} (sym slotsExact) inside) child parent component
          (trans (sym (atLabel id slot at)) label) of
        (row ** (inRows, childName, parentName, role)) => (slot ** row ** (at, inRows, childName, parentName, role))
      where
        0 atLabel : (id : Nat) -> (slot : GuardSlot name key world error value) -> slotAt (first :: rest) id = Just slot ->
          slotLabel first rest id = slotAction slot
        atLabel id slot found = rewrite found in Refl

    0 distinctRows : (rowX, rowY : RegistrationEvent name key world error value) -> Elem rowX sourceRows -> Elem rowY sourceRows ->
      eventChild rowX = childX -> eventChild rowY = childY -> Not (birthSite rowX = birthSite rowY)
    distinctRows rowX rowY inRowsX inRowsY rawX rawY same = apart (sameActorReadSameID (slotLabel first rest) ids word unique
      x y inX inY childX parent componentX componentY exactX
      (trans exactY (cong (\owner => OInsert owner (ChildOf parent) componentY)
        (trans (sym rawY) (trans (sym (cong eventChild (nativeFiniteResolveRow birthSite
          (nativeBirthOrdinalsDistinct (rightChronologyScan (retainedBirthChronologies (orchestrationSlots roster)))) inRowsX inRowsY same))) rawX)))))

private
0 rootClassIsTrue : {name, a : Type} -> (ne : DecEq name) -> (classify : a -> DecodeClass name) -> (x : a) ->
  classify x = rootClass -> classMember (classEquality @{ne}) classify rootClass x = True
rootClassIsTrue ne classify x same = classIncluded ne classify rootClass x same

private
0 classTagZeroImpossible : {i : Nat} -> Not (S i = Z)
classTagZeroImpossible Refl impossible

private
0 nonrootClassIsFalse : {name, a : Type} -> (ne : DecEq name) -> (classify : a -> DecodeClass name) -> (x : a) ->
  {tag : Nat} -> fst (classify x) = S tag -> classMember (classEquality @{ne}) classify rootClass x = False
nonrootClassIsFalse ne classify x tagged = classExcluded ne classify rootClass x
  (\same => classTagZeroImpossible (trans (sym tagged) (cong fst same)))

private
0 classRootAtNativeCut :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (s : SystemState name key value world error) -> (act : Action name key value world error) ->
  classMember (classEquality @{ne}) fst rootClass (classifyNative ne s act, act) = rootCommand ne s act
classRootAtNativeCut ne s (OInsert n Root c) = rootClassIsTrue ne fst (rootClass, OInsert n Root c) Refl
classRootAtNativeCut ne s (OInsert n (ChildOf p) c) = nonrootClassIsFalse ne fst (birthClass n, OInsert n (ChildOf p) c) Refl
classRootAtNativeCut {name} {key} {world} {error} {value} ne s (ORetire n) = readFlag (rootCommand ne s (the (Action name key value world error) (ORetire n))) Refl
  where
    0 readFlag : (flag : Bool) -> rootCommand ne s (the (Action name key value world error) (ORetire n)) = flag ->
      classMember (classEquality @{ne}) fst rootClass (classifyNative ne s (the (Action name key value world error) (ORetire n)), the (Action name key value world error) (ORetire n)) = flag
    readFlag False known = rewrite known in nonrootClassIsFalse ne fst (controlClass False n, the (Action name key value world error) (ORetire n)) Refl
    readFlag True known = rewrite known in rootClassIsTrue ne fst (rootClass, the (Action name key value world error) (ORetire n)) Refl
classRootAtNativeCut {name} {key} {world} {error} {value} ne s (ORemove n) = readFlag (rootCommand ne s (the (Action name key value world error) (ORemove n))) Refl
  where
    0 readFlag : (flag : Bool) -> rootCommand ne s (the (Action name key value world error) (ORemove n)) = flag ->
      classMember (classEquality @{ne}) fst rootClass (classifyNative ne s (the (Action name key value world error) (ORemove n)), the (Action name key value world error) (ORemove n)) = flag
    readFlag False known = rewrite known in nonrootClassIsFalse ne fst (controlClass True n, the (Action name key value world error) (ORemove n)) Refl
    readFlag True known = rewrite known in rootClassIsTrue ne fst (rootClass, the (Action name key value world error) (ORemove n)) Refl
classRootAtNativeCut {name} {key} {world} {error} {value} ne s (LBegin n) = nonrootClassIsFalse ne fst (activationClass n, the (Action name key value world error) (LBegin n)) Refl
classRootAtNativeCut {name} {key} {world} {error} {value} ne s (LAdvance n) = nonrootClassIsFalse ne fst (activationClass n, the (Action name key value world error) (LAdvance n)) Refl
classRootAtNativeCut {name} {key} {world} {error} {value} ne s (LDivert n) = nonrootClassIsFalse ne fst (activationClass n, the (Action name key value world error) (LDivert n)) Refl
classRootAtNativeCut {name} {key} {world} {error} {value} ne s (LLeave n) = nonrootClassIsFalse ne fst (activationClass n, the (Action name key value world error) (LLeave n)) Refl
classRootAtNativeCut {name} {key} {world} {error} {value} ne s (LUnload n) = nonrootClassIsFalse ne fst (activationClass n, the (Action name key value world error) (LUnload n)) Refl

private
0 classFlagsReadPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {first, end : SystemState name key value world error} -> (tape : Transitions first end) ->
  map (classMember (classEquality @{ne}) fst rootClass) (classedNativeWord ne tape) = rootFlags ne tape
classFlagsReadPhysical ne NoTransitions = Refl
classFlagsReadPhysical ne (MoreTransitions {first} step rest) = cong2 (::)
  (classRootAtNativeCut ne first (transitionAction step)) (classFlagsReadPhysical ne rest)

private
0 generatedControlClassNonRoot :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (rank : Nat) -> (action : Action name key value world error) ->
  classMember (classEquality @{ne}) fst rootClass (classedSlot (MkGuardSlot GeneratedControlSlot rank action)) = False
generatedControlClassNonRoot ne rank (OInsert n p c) = nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot GeneratedControlSlot rank (OInsert n p c))) Refl
generatedControlClassNonRoot {name} {key} {world} {error} {value} ne rank (ORetire n) =
  nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot GeneratedControlSlot rank (the (Action name key value world error) (ORetire n)))) Refl
generatedControlClassNonRoot {name} {key} {world} {error} {value} ne rank (ORemove n) =
  nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot GeneratedControlSlot rank (the (Action name key value world error) (ORemove n)))) Refl
generatedControlClassNonRoot {name} {key} {world} {error} {value} ne rank (LBegin n) =
  nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot GeneratedControlSlot rank (the (Action name key value world error) (LBegin n)))) Refl
generatedControlClassNonRoot {name} {key} {world} {error} {value} ne rank (LAdvance n) =
  nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot GeneratedControlSlot rank (the (Action name key value world error) (LAdvance n)))) Refl
generatedControlClassNonRoot {name} {key} {world} {error} {value} ne rank (LDivert n) =
  nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot GeneratedControlSlot rank (the (Action name key value world error) (LDivert n)))) Refl
generatedControlClassNonRoot {name} {key} {world} {error} {value} ne rank (LLeave n) =
  nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot GeneratedControlSlot rank (the (Action name key value world error) (LLeave n)))) Refl
generatedControlClassNonRoot {name} {key} {world} {error} {value} ne rank (LUnload n) =
  nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot GeneratedControlSlot rank (the (Action name key value world error) (LUnload n)))) Refl

private
0 classRootAtSlot :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (slot : GuardSlot name key world error value) ->
  classMember (classEquality @{ne}) fst rootClass (classedSlot slot) = chainRole RootChain (slotRole slot)
classRootAtSlot ne (MkGuardSlot RootInputSlot rank act) = rootClassIsTrue ne fst (classedSlot (MkGuardSlot RootInputSlot rank act)) Refl
classRootAtSlot ne (MkGuardSlot (RegistrationSlot parent pos) rank act) =
  nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot (RegistrationSlot parent pos) rank act)) Refl
classRootAtSlot ne (MkGuardSlot GeneratedControlSlot rank act) = generatedControlClassNonRoot ne rank act
classRootAtSlot ne (MkGuardSlot (ActivationSlot pos) rank act) =
  nonrootClassIsFalse ne fst (classedSlot (MkGuardSlot (ActivationSlot pos) rank act)) Refl

private
0 knownRootClass :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  (id : Nat) -> Elem id (numberSlots 0 (length (first :: rest))) ->
  classMember (classEquality @{ne}) fst rootClass (classedID first rest id) = inInputChain RootChain (first :: rest) id
knownRootClass ne first rest id member = case readNumberedSlot (first :: rest) id member of
  (slot ** (_, present)) => trans (cong (classMember (classEquality @{ne}) fst rootClass) (classedIDPresent first rest id slot present))
    (trans (classRootAtSlot ne slot) (sym (rewrite present in Refl)))

private
0 mapAtMembers : {a, b : Type} -> (f, g : a -> b) -> (xs : List a) ->
  ((item : a) -> Elem item xs -> f item = g item) -> map f xs = map g xs
mapAtMembers f g [] agree = Refl
mapAtMembers f g (head :: rest) agree = cong2 (::) (agree head Here)
  (mapAtMembers f g rest (\item, later => agree item (There later)))

private
0 filterAtMembers : {a : Type} -> (p, q : a -> Bool) -> (xs : List a) ->
  ((item : a) -> Elem item xs -> p item = q item) -> filter p xs = filter q xs
filterAtMembers p q [] agree = Refl
filterAtMembers p q (head :: tail) agree with (q head) proof observed
  filterAtMembers p q (head :: tail) agree | False = rewrite trans (agree head Here) observed in
    filterAtMembers p q tail (\item, later => agree item (There later))
  filterAtMembers p q (head :: tail) agree | True = rewrite trans (agree head Here) observed in
    cong (head ::) (filterAtMembers p q tail (\item, later => agree item (There later)))

private
0 classTestThroughID :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  (group : DecodeClass name) -> (id : Nat) -> classMember (classEquality @{ne}) (fst . classedID first rest) group id =
  classMember (classEquality @{ne}) fst group (classedID first rest id)
classTestThroughID ne first rest group id = case decEq @{classEquality @{ne}} (fst (classedID first rest id)) group of
  Yes same => trans (classIncluded ne (fst . classedID first rest) group id same)
    (sym (classIncluded ne fst group (classedID first rest id) same))
  No apart => trans (classExcluded ne (fst . classedID first rest) group id apart)
    (sym (classExcluded ne fst group (classedID first rest id) apart))

private
0 rootFilterOfClasses :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) -> (ids : List Nat) ->
  Reorders (numberSlots 0 (length (first :: rest))) ids ->
  classWord (classEquality @{ne}) (fst . classedID first rest) rootClass ids = chainSlots RootChain (first :: rest) ids
rootFilterOfClasses ne first rest ids reordered =
  filterAtMembers (classMember (classEquality @{ne}) (fst . classedID first rest) rootClass) (inInputChain RootChain (first :: rest)) ids
    (\id, found => trans (classTestThroughID ne first rest rootClass id)
      (knownRootClass ne first rest id (snd (reordersSameVertices reordered id) found)))

private
0 classTemplateCommutes :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  (group : DecodeClass name) -> (word : List Nat) ->
  map (classedID first rest) (classWord (classEquality @{ne}) (fst . classedID first rest) group word) =
  classWord (classEquality @{ne}) fst group (map (classedID first rest) word)
classTemplateCommutes ne first rest group [] = Refl
classTemplateCommutes {name} {key} {world} {error} {value} ne first rest group (id :: tail) =
  compare (classMember (classEquality @{ne}) fst group (classedID first rest id)) Refl
  where
    0 sameTest : classMember (classEquality @{ne}) (fst . classedID first rest) group id =
      classMember (classEquality @{ne}) fst group (classedID first rest id)
    sameTest = classTestThroughID ne first rest group id

    0 compare : (chosen : Bool) -> classMember (classEquality @{ne}) fst group (classedID first rest id) = chosen ->
      map (classedID first rest) (classWord (classEquality @{ne}) (fst . classedID first rest) group (id :: tail)) =
      classWord (classEquality @{ne}) fst group (map (classedID first rest) (id :: tail))
    compare False exact = rewrite trans sameTest exact in rewrite exact in classTemplateCommutes ne first rest group tail
    compare True exact = rewrite trans sameTest exact in rewrite exact in
      cong (classedID first rest id ::) (classTemplateCommutes ne first rest group tail)

private
record FullReferenceDecode {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) (first : GuardSlot name key world error value) (rest : List (GuardSlot name key world error value))
  {initial, end : SystemState name key value world error} (reference : Transitions initial end) where
  constructor MkFullReferenceDecode
  0 referenceIDs : List Nat
  0 referencePermutation : Reorders (numberSlots 0 (length (first :: rest))) referenceIDs
  0 referenceWord : CanonicalWord ne ke (map (slotLabel first rest) referenceIDs) reference
  0 referenceClassOrder : (group : DecodeClass name) ->
    classWord (classEquality @{ne}) (fst . classedID first rest) group (numberSlots 0 (length (first :: rest))) =
    classWord (classEquality @{ne}) (fst . classedID first rest) group referenceIDs
  0 referenceRootFlags : RootFlagsAtIDs ne reference referenceIDs (inInputChain RootChain (first :: rest))

||| Use lane 2's complete class comparison and exact slot decoder. Keep
||| its full classed readback long enough to recover root flags at physical
||| cuts, in addition to the action and chronology projections.
private
0 decodeReferenceWithRootFlags :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} ->
  (right : Transitions initial endR) -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  commonGuardSlots ne roster = first :: rest -> FullReferenceDecode ne ke first rest (reducedTrace reduction)
decodeReferenceWithRootFlags {name} {key} {world} {error} {value} ne ke protocol right {inputs} roster cap reduction first rest slotsExact =
  case decodeClassInterleaving (classEquality @{ne}) (fst . classedID first rest) fst (classedID first rest)
      (numberSlots 0 (length (first :: rest))) (numberSlotsDistinct 0 (length (first :: rest)))
      (classedNativeWord ne (reducedTrace reduction)) projections of
    MkDecodedInterleaving ids reordered labelled preserved =>
      MkFullReferenceDecode ids reordered (readActualWord ids labelled) preserved
        (rootFlagsFromPhysicalIDs ne (reducedTrace reduction) ids (inInputChain RootChain (first :: rest)) (readRootFlags ids reordered labelled))
  where
    0 projections : (group : DecodeClass name) ->
      map (classedID first rest) (classWord (classEquality @{ne}) (fst . classedID first rest) group (numberSlots 0 (length (first :: rest)))) =
      classWord (classEquality @{ne}) fst group (classedNativeWord ne (reducedTrace reduction))
    projections group = trans (classTemplateCommutes ne first rest group (numberSlots 0 (length (first :: rest))))
      (trans (cong (classWord (classEquality @{ne}) fst group) (classedIDsReadRoster first rest))
        (trans (sym (cong (classWord (classEquality @{ne}) fst group . map classedSlot) slotsExact))
          (commonAlphabetRightProjection ne ke protocol right inputs roster cap reduction group)))

    0 readActualWord : (ids : List Nat) -> map (classedID first rest) ids = classedNativeWord ne (reducedTrace reduction) ->
      CanonicalWord ne ke (map (slotLabel first rest) ids) (reducedTrace reduction)
    readActualWord ids exact = replace {p = \actions => CanonicalWord ne ke actions (reducedTrace reduction)}
      (sym (trans (sym (mapFusion snd (classedID first rest) ids))
        (trans (cong (map snd) exact) (dropNativeClasses ne (reducedTrace reduction)))))
      (physicalCanonicalWord (replayAligned (chainReplayCapital (reducedPremises reduction))))

    0 readRootFlags : (ids : List Nat) -> Reorders (numberSlots 0 (length (first :: rest))) ids ->
      map (classedID first rest) ids = classedNativeWord ne (reducedTrace reduction) ->
      rootFlags ne (reducedTrace reduction) = map (inInputChain RootChain (first :: rest)) ids
    readRootFlags ids reordered exact = trans (sym (classFlagsReadPhysical ne (reducedTrace reduction)))
      (trans (cong (map (classMember (classEquality @{ne}) fst rootClass)) (sym exact))
        (trans (mapFusion (classMember (classEquality @{ne}) fst rootClass) (classedID first rest) ids)
          (mapAtMembers (classMember (classEquality @{ne}) fst rootClass . classedID first rest) (inInputChain RootChain (first :: rest)) ids
            (\id, found => knownRootClass ne first rest id (snd (reordersSameVertices reordered id) found)))))

private
0 emptyReferenceInputs :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> {reference : Transitions initial end} ->
  CanonicalWord ne ke [] reference ->
  ReplayInvariantBundle name key world error value protocol ne ke reference ->
  ReplayInvariantBundle name key world error value protocol ne ke (NoTransitions {state = initial}) ->
  NativeCandidateInputMatch ne ke protocol reference (NoTransitions {state = initial}) identityNameBijection
emptyReferenceInputs {name} {key} {world} {error} {value} ne ke protocol {initial} WordEnd referenceCap selectedCap =
  MkNativeCandidateInputMatch inputs (MkNativeEpisodeInputs referenceCap selectedCap unique unique
    (generatedOrchestrationForgetOrder (generatedOrchestrationReflexive name key world error value ne NoTransitions))) Refl
  where
    0 unique : UniqueRawNameInsertions name key world error value ne ke (NoTransitions {state = initial})
    unique = MkUniqueRawNameInsertions (\actor, parent, _, component, _, birth, _ => void (nothingIsNotJust
      (rawClosingActionAtLocated name key world error value NoTransitions (OInsert actor parent component) birth)))

    0 reg : RegistrationCorrespondenceByGeneration ne identityRegistrationGenerationBijection
      (NoTransitions {state = initial}) (NoTransitions {state = initial})
    reg = MkRegistrationCorrespondenceByGeneration emptyRegistrationIndex emptyRegistrationIndex RegistrationCorrespondenceEnd

    0 inputs : SameOrchestrationModuloGenerated ne ke (NoTransitions {state = initial}) (NoTransitions {state = initial})
    inputs = MkSameOrchestrationModuloGenerated identityRegistrationGenerationBijection SameExternalOrchestrationEnd
      ExternalRootBirthCorrespondenceEnd reg (MkCurrentEndpointRenaming identityNameBijection
        (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
        (\actor, stamp, found => void (nothingIsNotJust found)) (\actor, stamp, found => void (nothingIsNotJust found)))

||| The endpoint of the very same selected native candidate preserves both
||| source observations; no endpoint relation between withdrawn entries is
||| asserted. The right reference map is literally identity on raw names.
public export
0 CommonCandidateEndpointAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  ClosingFreeReduction name key world error value protocol ne ke left ->
  ClosingFreeReduction name key world error value protocol ne ke right ->
  SystemState name key value world error -> Type
CommonCandidateEndpointAgreement inputs reductionL reductionR selectedEnd =
  (NativeCandidatePreserves (composeNameBijection (currentNameBijection (endpointRenaming inputs)) identityNameBijection) selectedEnd reductionL,
   NativeCandidatePreserves identityNameBijection selectedEnd reductionR)

||| Repaired native Theorem 73(1), endpoint preservation (line 2302): the
||| actual checked common candidate preserves both source observations.
||| The argument inspects the selected IDs, not an arbitrary new execution.
||| The reference Lemma-72 decoding and native least-word certificate are
||| already producer outputs; endpoint agreement is not a premise.
export
0 observeNativeCommonCandidate :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} -> (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (roster : CommonGuardRoster inputs) ->
  (reductionL : ClosingFreeReduction name key world error value protocol ne ke left) ->
  (reductionR : ClosingFreeReduction name key world error value protocol ne ke right) ->
  (picked : NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster)) ->
  CommonCandidateEndpointAgreement inputs reductionL reductionR (certifiedFinal (checkedCommonExecution (checkedSelection picked)))
observeNativeCommonCandidate {name} {key} {world} {error} {value} ne ke protocol {initial} left right inputs cap roster reductionL reductionR picked =
  complete (commonGuardSlots ne roster) Refl (checkedSelection picked) (selectedCapital picked) (selectedClosingFree picked)
  where
    0 reducedCap : ReplayInvariantBundle name key world error value protocol ne ke (reducedTrace reductionR)
    reducedCap = chainReplayCapital (reducedPremises reductionR)

    0 reducedUnique : UniqueRawNameInsertions name key world error value ne ke (reducedTrace reductionR)
    reducedUnique = uniqueInsertionsAfterReduction name key world error value ne ke protocol reductionR (nativeRightUnique cap)

    0 sealRight : {chosen : SystemState name key value world error} -> NativeCandidatePreserves identityNameBijection chosen reductionR ->
      CommonCandidateEndpointAgreement inputs reductionL reductionR chosen
    sealRight same = (nativeCandidateOtherEndpoint ne ke protocol left right inputs cap reductionL reductionR identityNameBijection same, same)

    0 complete : (slots : List (GuardSlot name key world error value)) -> commonGuardSlots ne roster = slots ->
      (checked : CommonCheckedWord ne ke protocol initial slots) ->
      ReplayInvariantBundle name key world error value protocol ne ke (certifiedTrace (checkedCommonExecution checked)) ->
      NoClosingEpisodes name key world error value ne ke (certifiedTrace (checkedCommonExecution checked)) ->
      CommonCandidateEndpointAgreement inputs reductionL reductionR (certifiedFinal (checkedCommonExecution checked))
    complete [] exact (CommonEmptyWord _ _) selectedCap selectedOpen =
      case replace {p = \slots => DecodedReferenceWord ne ke slots (reducedTrace reductionR)} exact
          (decodeReferenceReduction ne ke protocol right inputs roster cap reductionR) of
        DecodedNoSlots word => finishEmpty (emptyReferenceInputs ne ke protocol word reducedCap selectedCap)
      where
        0 finishEmpty : NativeCandidateInputMatch ne ke protocol (reducedTrace reductionR) (NoTransitions {state = initial}) identityNameBijection ->
          CommonCandidateEndpointAgreement inputs reductionL reductionR initial
        finishEmpty matched = sealRight (replace {p = \rho => NativeCandidatePreserves rho initial reductionR} (candidateAcceptedNames matched)
          (nativeCandidateThroughReduction ne ke protocol right NoTransitions (MkCanonicalizationPremises (nativeRightReplay cap)) reductionR
            (candidateInputs matched) (candidateInputCapital matched) selectedOpen))
    complete (first :: rest) exact (CommonNonemptyWord checked) selectedCap selectedOpen =
      finish (decodeReferenceWithRootFlags ne ke protocol right roster cap reductionR first rest exact)
      where
        0 selectedIDs : List Nat
        selectedIDs = selectedWord (selectedFromSlots checked)

        0 selectedNative : GuardCheckedWord name key world error value ne ke initial (guardRosterEdge ne (first :: rest))
          (slotLabel first rest) selectedIDs
        selectedNative = nativeGuardWord (selectedWitness (selectedFromSlots checked))

        0 selectedPerm : Reorders (numberSlots 0 (length (first :: rest))) selectedIDs
        selectedPerm = occurrenceEnumerationSound (numberSlots 0 (length (first :: rest))) (enumerated (selectedFromSlots checked))

        0 pairIDs : FullReferenceDecode ne ke first rest (reducedTrace reductionR) ->
          NativeCandidateIDs ne ke (reducedTrace reductionR) (certifiedTrace (selectedNativeTape checked))
        pairIDs readback = MkNativeCandidateIDs (slotLabel first rest) (referenceIDs readback) selectedIDs
          (reordersUnique (referencePermutation readback) (numberSlotsDistinct 0 (length (first :: rest))))
          (reordersUnique selectedPerm (numberSlotsDistinct 0 (length (first :: rest))))
          (referenceWord readback) (wordEvidence (checkedWordRun selectedNative))
          (\id, found => fst (reordersSameVertices selectedPerm id) (snd (reordersSameVertices (referencePermutation readback) id) found))
          (\id, found => fst (reordersSameVertices (referencePermutation readback) id) (snd (reordersSameVertices selectedPerm id) found))

        0 rootChain : (readback : FullReferenceDecode ne ke first rest (reducedTrace reductionR)) ->
          chainSlots RootChain (first :: rest) (referenceIDs readback) = chainSlots RootChain (first :: rest) selectedIDs
        rootChain readback = trans (sym (rootFilterOfClasses ne first rest (referenceIDs readback) (referencePermutation readback)))
          (trans (sym (referenceClassOrder readback rootClass))
            (trans (rootFilterOfClasses ne first rest (numberSlots 0 (length (first :: rest))) (rosterRefl (numberSlots 0 (length (first :: rest)))))
              (keptRootSlots checked)))
          where
            0 rosterRefl : (ids : List Nat) -> Reorders ids ids
            rosterRefl [] = EmptyReorder
            rosterRefl (_ :: tail) = InsertReorder (rosterRefl tail) OccurrenceFirst

        0 finish : FullReferenceDecode ne ke first rest (reducedTrace reductionR) ->
          CommonCandidateEndpointAgreement inputs reductionL reductionR (certifiedFinal (selectedNativeTape checked))
        finish readback = nativeChosenEndpointsFromRootChain ne ke protocol left right inputs cap reductionL reductionR
          (certifiedTrace (selectedNativeTape checked)) selectedCap selectedOpen (pairIDs readback)
          (inInputChain RootChain (first :: rest)) (referenceRootFlags readback) (rootChain readback)
          (rightDecodedGuardChronology ne ke protocol roster cap reductionR first rest exact (referenceIDs readback)
            (referencePermutation readback) (referenceWord readback) (referenceClassOrder readback))
          (chosenChronology selectedNative)
          (commonBirthSlotsComparable ne roster first rest exact (referenceIDs readback) (referencePermutation readback)
            (referenceWord readback) reducedUnique)

||| Repaired native Theorem 73(1) (lines 2302–2305): select the actual least
||| guard-checked common execution and prove it preserves the two source
||| endpoints. Withdrawal is exactly Lemma 72, controls are compared on
||| the real Lemma-57 leaf prunings, and the original ambient states and
||| ordered tables agree exactly at the same respective Lemma-56 maps.
||| No endpoint equation, witness replay, or candidate existence premise is
||| needed. The two-map result uses identity in the reference namespace.
export
0 nativeTheorem73Part1 :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) -> (ke : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> (cap : NativeEpisodeInputs protocol inputs) ->
  (roster : CommonGuardRoster inputs **
    picked : NativeCommonCandidate ne ke protocol initial (commonGuardSlots ne roster) **
    CommonCandidateEndpointAgreement inputs
      (deleteAllClosingEpisodesSpike ne ke protocol left (MkCanonicalizationPremises (nativeLeftReplay cap)))
      (deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises (nativeRightReplay cap)))
      (certifiedFinal (checkedCommonExecution (checkedSelection picked))))
nativeTheorem73Part1 ne ke protocol initial left right inputs cap =
  case normalizeNativeCommonCandidate ne ke protocol initial left right inputs cap of
    (roster ** picked) => (roster ** picked ** observeNativeCommonCandidate ne ke protocol left right inputs cap roster
      (deleteAllClosingEpisodesSpike ne ke protocol left (MkCanonicalizationPremises (nativeLeftReplay cap)))
      (deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises (nativeRightReplay cap))) picked)

||| Endpoint observation is proof-only: the actual native word remains the
||| stable least checked word of precisely that independently built roster.
export
0 nativeTheorem73Part1WordReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (cap : NativeEpisodeInputs protocol inputs) ->
  normalizedNativeActions (fst (snd (nativeTheorem73Part1 ne ke protocol initial left right inputs cap))) =
  normalizedNativeActions (stableNativeCandidate (normalizeStableReferenceReduction ne ke protocol initial right inputs
    (commonGuardRoster ne ke protocol left right inputs cap) cap
    (deleteAllClosingEpisodesSpike ne ke protocol right (MkCanonicalizationPremises (nativeRightReplay cap)))))
nativeTheorem73Part1WordReadback ne ke protocol initial left right inputs cap with
    (normalizeNativeCommonCandidate ne ke protocol initial left right inputs cap) proof selected
  nativeTheorem73Part1WordReadback ne ke protocol initial left right inputs cap | (roster ** picked) =
    cong (\(_ ** plan) => normalizedNativeActions plan)
      (trans (sym selected) (normalizeNativeCommonCandidateReadback ne ke protocol initial left right inputs cap))
