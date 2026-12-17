module DGamma.CP5CanonicalDecodeReduced

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalClassAlphabet
import DGamma.CP5CanonicalCheckedWord

import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalReducedCatalogue
import DGamma.CP5CanonicalReducedClasses
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5L3R65ReadActiveRow
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameInsertions

import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
data ValidClass : {name : Type} -> DecodeClass name -> Type where
  RootInputClass : {name : Type} -> ValidClass (rootClass {name})
  ChildBirthClass : {name : Type} -> (actor : name) -> ValidClass (birthClass actor)
  ChildRetireClass : {name : Type} -> (actor : name) -> ValidClass (controlClass False actor)
  ChildRemoveClass : {name : Type} -> (actor : name) -> ValidClass (controlClass True actor)
  EpisodeActorClass : {name : Type} -> (actor : name) -> ValidClass (activationClass actor)

export
0 classDecision : {name : Type} -> (group : DecodeClass name) -> Dec (ValidClass group)
classDecision (0, Nothing) = Yes RootInputClass
classDecision (1, Just actor) = Yes (ChildBirthClass actor)
classDecision (2, Just actor) = Yes (ChildRetireClass actor)
classDecision (3, Just actor) = Yes (ChildRemoveClass actor)
classDecision (4, Just actor) = Yes (EpisodeActorClass actor)
classDecision (0, Just _) = No zeroNotRoot
  where
    0 zeroNotRoot : {actor : name} -> Not (ValidClass (0, Just actor))
    zeroNotRoot RootInputClass impossible
classDecision (S tag, Nothing) = No noActor
  where
    0 noActor : {tag : Nat} -> Not (ValidClass (S tag, the (Maybe name) Nothing))
    noActor RootInputClass impossible
    noActor (ChildBirthClass _) impossible
    noActor (ChildRetireClass _) impossible
    noActor (ChildRemoveClass _) impossible
    noActor (EpisodeActorClass _) impossible
classDecision (S (S (S (S (S more)))), Just actor) = No noSuchClass
  where
    0 noSuchClass : {remaining : Nat} -> {actor : name} -> Not (ValidClass (5 + remaining, Just actor))
    noSuchClass RootInputClass impossible
    noSuchClass (ChildBirthClass _) impossible
    noSuchClass (ChildRetireClass _) impossible
    noSuchClass (ChildRemoveClass _) impossible
    noSuchClass (EpisodeActorClass _) impossible

private
0 nativeClassValid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> (action : Action name key value world error) ->
  ValidClass (classifyNative ne cut action)
nativeClassValid ne cut (OInsert _ Root _) = RootInputClass
nativeClassValid ne cut (OInsert actor (ChildOf _) _) = ChildBirthClass actor
nativeClassValid {name} {key} {world} {error} {value} ne cut (ORetire actor) = observe
  (rootCommand ne cut (the (Action name key value world error) (ORetire actor))) Refl
  where
    0 observe : (root : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORetire actor)) = root ->
      ValidClass (classifyNative ne cut (the (Action name key value world error) (ORetire actor)))
    observe True seen = rewrite seen in RootInputClass
    observe False seen = rewrite seen in ChildRetireClass actor
nativeClassValid {name} {key} {world} {error} {value} ne cut (ORemove actor) = observe
  (rootCommand ne cut (the (Action name key value world error) (ORemove actor))) Refl
  where
    0 observe : (root : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORemove actor)) = root ->
      ValidClass (classifyNative ne cut (the (Action name key value world error) (ORemove actor)))
    observe True seen = rewrite seen in RootInputClass
    observe False seen = rewrite seen in ChildRemoveClass actor
nativeClassValid ne cut (LBegin actor) = EpisodeActorClass actor
nativeClassValid ne cut (LAdvance actor) = EpisodeActorClass actor
nativeClassValid ne cut (LDivert actor) = EpisodeActorClass actor
nativeClassValid ne cut (LLeave actor) = EpisodeActorClass actor
nativeClassValid ne cut (LUnload actor) = EpisodeActorClass actor

export
0 dropInvalidNativeClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  (group : DecodeClass name) -> Not (ValidClass group) -> classWord (classEquality @{ne}) fst group (classedNativeWord ne trace) = []
dropInvalidNativeClass ne NoTransitions group invalid = Refl
dropInvalidNativeClass ne (MoreTransitions {first} step rest) group invalid =
  rewrite classExcluded ne fst group (classifyNative ne first (transitionAction step), transitionAction step)
    (\same => invalid (replace {p = ValidClass} same (nativeClassValid ne first (transitionAction step)))) in
  dropInvalidNativeClass ne rest group invalid

private
0 controlClassValid : {name : Type} -> (kind : Bool) -> (actor : name) -> ValidClass (controlClass kind actor)
controlClassValid False actor = ChildRetireClass actor
controlClassValid True actor = ChildRemoveClass actor

private
0 disjointRoot : {name : Type} -> {group : DecodeClass name} -> ValidClass group -> Not (group = rootClass) -> Not (rootClass = group)
disjointRoot valid other same = other (sym same)

private
0 classJoin : {name, a : Type} -> (ne : DecEq name) -> (query : DecodeClass name) ->
  (a0, a1, a2, a3 : List (DecodeClass name, a)) -> {q0, q1, q2, q3 : List (DecodeClass name, a)} ->
  classWord (classEquality @{ne}) fst query a0 = q0 -> classWord (classEquality @{ne}) fst query a1 = q1 ->
  classWord (classEquality @{ne}) fst query a2 = q2 -> classWord (classEquality @{ne}) fst query a3 = q3 ->
  classWord (classEquality @{ne}) fst query (a0 ++ a1 ++ a2 ++ a3) = q0 ++ q1 ++ q2 ++ q3
classJoin ne query a0 a1 a2 a3 q0 q1 q2 q3 = trans (appendClassWord (classEquality @{ne}) fst query a0 (a1 ++ a2 ++ a3))
  (cong2 (++) q0 (trans (appendClassWord (classEquality @{ne}) fst query a1 (a2 ++ a3))
    (cong2 (++) q1 (trans (appendClassWord (classEquality @{ne}) fst query a2 a3) (cong2 (++) q2 q3)))))

private
0 seekBirthRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (events : List (RegistrationEvent name key world error value)) ->
  Either ((event : RegistrationEvent name key world error value) -> Elem event events -> Not (eventChild event = actor))
    (event : RegistrationEvent name key world error value ** (Elem event events, eventChild event = actor))
seekBirthRow ne actor [] = Left (\_, none, _ => uninhabited none)
seekBirthRow {name} {key} {world} {error} {value} ne actor (head :: rest) = case decEq @{ne} (eventChild head) actor of
  Yes same => Right (head ** (Here, same))
  No different => case seekBirthRow ne actor rest of
    Right (event ** (appears, same)) => Right (event ** (There appears, same))
    Left outside => Left (absent different outside)
  where
    0 absent : Not (eventChild head = actor) ->
      ((event : RegistrationEvent name key world error value) -> Elem event rest -> Not (eventChild event = actor)) ->
      (event : RegistrationEvent name key world error value) -> Elem event (head :: rest) -> Not (eventChild event = actor)
    absent different outside _ Here = different
    absent different outside event (There later) = outside event later

private
0 noReferenceSupport : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> NativeEpisodeInputs protocol inputs ->
  (support : SupportOrderingCapital name key world error value ne ke endL) -> (actor : name) ->
  Not (Elem (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) (orderedSupportNames support)) ->
  isSupported @{ne} @{ke} actor endR = False
noReferenceSupport {name} {key} {world} {error} {value} ne ke {endL} {endR} inputs capital support actor outside =
  inspect (isSupported @{ne} @{ke} actor endR) Refl
  where
    0 refute : L3R65ActiveRow ne endL (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) -> Void
    refute (MkL3R65ActiveRow component parent bit table undo view found) = outside
      (orderComplete (orderedSupportLinearization support) (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
        (trans (replaySupportMatchesActive (nativeLeftReplay capital) (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
          (l3r47ActiveAtLookup ne endL (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
            (MkFiber component parent bit table (Active undo view)) found)))
    0 inspect : (seen : Bool) -> isSupported @{ne} @{ke} actor endR = seen -> isSupported @{ne} @{ke} actor endR = False
    inspect False no = no
    inspect True yes = void (refute (nativeActiveFromRight inputs (nativePaired capital) (nativeLeftUnique capital) (nativeRightUnique capital)
      (nativeLeftReplay capital) (nativeRightReplay capital) actor
      (l3r65ReadActiveRow ne endR actor (trans (sym (replaySupportMatchesActive (nativeRightReplay capital) actor)) yes))))

private
0 rightEpisodeClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) -> NativeEpisodeInputs protocol inputs ->
  (life : PairedActivationRoster inputs) -> (reduction : ClosingFreeReduction name key world error value protocol ne ke right) -> (actor : name) ->
  classWord (classEquality @{ne}) fst (activationClass actor)
    (classedEpisodeWords (orderedSupportNames (rosterSupportOrder life)) (rosterActivation life)) =
  classWord (classEquality @{ne}) fst (activationClass actor) (classedNativeWord ne (reducedTrace reduction))
rightEpisodeClass {name} {key} {world} {error} {value} ne ke protocol inputs capital life reduction actor =
  case isElem @{ne} (renameBackward mapping actor) support of
    Yes present => replace {p = \reference => classWord (classEquality @{ne}) fst (activationClass reference) episodes =
        classWord (classEquality @{ne}) fst (activationClass reference) (classedNativeWord ne (reducedTrace reduction))}
      (renameRightInverse mapping actor) (atImage present)
    No absent => trans (skipEpisodeAlphabet ne (activationClass actor) support (rosterActivation life)
      (\other, later, same => absent (replace {p = \n => Elem n support}
        (trans (sym (renameLeftInverse mapping other)) (cong (renameBackward mapping) (justInjective (cong snd same)))) later)))
      (sym (reducedUnsupportedClassEmpty ne ke protocol reduction (nativeRightReplay capital) actor
        (noReferenceSupport ne ke inputs capital (rosterSupportOrder life) actor absent)))
  where
    0 mapping : NameBijection name
    mapping = currentNameBijection (endpointRenaming inputs)
    0 support : List name
    support = orderedSupportNames (rosterSupportOrder life)
    0 episodes : List (DecodeClass name, Action name key value world error)
    episodes = classedEpisodeWords support (rosterActivation life)

    0 atImage : (selected : Elem (renameBackward mapping actor) support) ->
      classWord (classEquality @{ne}) fst (activationClass (renameForward mapping (renameBackward mapping actor))) episodes =
      classWord (classEquality @{ne}) fst (activationClass (renameForward mapping (renameBackward mapping actor))) (classedNativeWord ne (reducedTrace reduction))
    atImage selected = trans (episodeAlphabetAt ne support (orderUnique (orderedSupportLinearization (rosterSupportOrder life)))
        (rosterActivation life) (renameBackward mapping actor) selected)
      (sym (trans (reducedActiveClassWord ne ke protocol reduction (renameForward mapping (renameBackward mapping actor))
          (rightActivationRow (rosterActivation life (renameBackward mapping actor) selected)))
        (cong (\c => map (activationClass (renameForward mapping (renameBackward mapping actor)),)
          (activationWord (renameForward mapping (renameBackward mapping actor)) (componentProgram c)))
          (rightActivationComponent (rosterActivation life (renameBackward mapping actor) selected)))))

private
0 rightBirthClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (source : Transitions initial end) ->
  {index : RegistrationIndexState name} -> (events : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex source index events ->
  (premises : CanonicalizationPremises name key world error value protocol ne ke source) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  UniqueRawNameInsertions name key world error value ne ke source -> (actor : name) ->
  classWord (classEquality @{ne}) fst (birthClass actor) (map birthLabel events) =
  classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne (reducedTrace reduction))
rightBirthClass ne ke protocol source events scanned premises reduction unique actor = case seekBirthRow ne actor events of
  Left absent => case reducedBirthClassCoverage ne ke protocol source scanned premises reduction unique actor of
    Left empty => trans (absentBirthAlphabet ne actor events absent) (sym empty)
    Right (event ** (appears, same, _)) => void (absent event appears same)
  Right (event ** (present, same)) => replace {p = \n => classWord (classEquality @{ne}) fst (birthClass n) (map birthLabel events) =
    classWord (classEquality @{ne}) fst (birthClass n) (classedNativeWord ne (reducedTrace reduction))} same
    (trans (retainedBirthAlphabet ne scanned unique event present) (sym (retainedBirthClass ne ke protocol scanned reduction unique event present)))

private
0 rightControlClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, end : SystemState name key value world error} -> (source : Transitions initial end) ->
  {index : RegistrationIndexState name} -> (events : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex source index events ->
  (premises : CanonicalizationPremises name key world error value protocol ne ke source) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke source) ->
  UniqueRawNameInsertions name key world error value ne ke source -> (kind : Bool) -> (actor : name) ->
  classWord (classEquality @{ne}) fst (controlClass kind actor) (map (controlLabel {key} {world} {error} {value})
    (referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] source)))) =
  classWord (classEquality @{ne}) fst (controlClass kind actor) (classedNativeWord ne (reducedTrace reduction))
rightControlClass {name} {key} {world} {error} {value} ne ke protocol source events scanned premises reduction unique kind actor =
  case seekBirthRow ne actor events of
    Left absent => trans (absentControlAlphabet ne scanned kind actor absent)
      (sym (reducedUnretainedControlClassEmpty ne ke protocol source scanned premises reduction kind actor absent))
    Right (event ** (present, same)) => replace {p = \n => classWord (classEquality @{ne}) fst (controlClass kind n) controls =
      classWord (classEquality @{ne}) fst (controlClass kind n) (classedNativeWord ne (reducedTrace reduction))} same (forEvent event present)
  where
    0 controls : List (DecodeClass name, Action name key value world error)
    controls = map controlLabel (referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] source)))
    0 forEvent : (event : RegistrationEvent name key world error value) -> Elem event events ->
      classWord (classEquality @{ne}) fst (controlClass kind (eventChild event)) controls =
      classWord (classEquality @{ne}) fst (controlClass kind (eventChild event)) (classedNativeWord ne (reducedTrace reduction))
    forEvent event present = trans (cong (\owner => classWord (classEquality @{ne}) fst (controlClass kind owner) controls)
      (sym (eventStampOwnsChild scanned event present)))
      (trans (retainedControlAlphabet ne scanned unique event present kind)
        (trans (cong (\owner => replicate (countControl ne kind (eventChildGeneration event)
            (referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] source))))
            (controlClass kind owner, generatedOrchestrationAction name key world error value kind owner))
          (eventStampOwnsChild scanned event present))
          (sym (reducedRetainedControlClass ne ke protocol source scanned (chainReplayCapital premises) reduction unique event present kind))))

private
sameTag : Nat -> Nat -> Bool
sameTag 0 0 = True
sameTag (S x) (S y) = sameTag x y
sameTag _ _ = False

private
0 sameTagSelf : (tag : Nat) -> sameTag tag tag = True
sameTagSelf 0 = Refl
sameTagSelf (S n) = sameTagSelf n

private
0 offTag : {name : Type} -> (actual, target : DecodeClass name) -> sameTag (fst actual) (fst target) = False -> Not (actual = target)
offTag actual _ no Refl = absurd (trans (sym no) (sameTagSelf (fst actual)))

||| Complete class coverage of the actual reference reduction. Every
||| occurrence is counted at its actual class, including physically removed
||| children and duplicate controls; unsupported activation classes are empty.
export
0 commonAlphabetRightProjection : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} ->
  (right : Transitions initial endR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke right) -> (query : DecodeClass name) ->
  classWord (classEquality @{ne}) fst query (map classedSlot (commonGuardSlots ne roster)) =
  classWord (classEquality @{ne}) fst query (classedNativeWord ne (reducedTrace reduction))
commonAlphabetRightProjection {name} {key} {world} {error} {value} ne ke protocol right inputs
    (MkCommonGuardRoster orchestration life) capital reduction query =
  trans (cong (classWord (classEquality @{ne}) fst query) (commonAlphabetClassed ne (MkCommonGuardRoster orchestration life)))
    (case classDecision query of
      Yes valid => dispatch query valid
      No invalid => trans (omitInvalid query invalid) (sym (dropInvalidNativeClass ne (reducedTrace reduction) query invalid)))
  where
    0 events : List (RegistrationEvent name key world error value)
    events = rightChronology (retainedBirthChronologies orchestration)
    0 stamped : List (Bool, RegistrationGeneration name)
    stamped = referenceControlRows (retainedControlWord ne (birthStamps events) id (l3r13ControlRoster ne 0 [] right))
    0 roots, controls, births, episodes : List (DecodeClass name, Action name key value world error)
    roots = map (rootClass,) (rootProjection ne right)
    controls = map controlLabel stamped
    births = map birthLabel events
    episodes = classedEpisodeWords (orderedSupportNames (rosterSupportOrder life)) (rosterActivation life)
    0 physical : List (DecodeClass name, Action name key value world error)
    physical = classedNativeWord ne (reducedTrace reduction)

    0 omitRoot : (group : DecodeClass name) -> Not (rootClass = group) -> classWord (classEquality @{ne}) fst group roots = []
    omitRoot group outside = homogeneousClassNone ne group rootClass (rootProjection ne right) outside
    0 omitControls : (group : DecodeClass name) -> ((kind : Bool) -> (actor : name) -> Not (controlClass kind actor = group)) ->
      classWord (classEquality @{ne}) fst group controls = []
    omitControls group outside = skipControlAlphabet ne group stamped outside
    0 omitBirths : (group : DecodeClass name) -> ((actor : name) -> Not (birthClass actor = group)) -> classWord (classEquality @{ne}) fst group births = []
    omitBirths group outside = skipBirthAlphabet ne group events outside
    0 omitEpisodes : (group : DecodeClass name) -> ((actor : name) -> Not (activationClass actor = group)) ->
      classWord (classEquality @{ne}) fst group episodes = []
    omitEpisodes group outside = skipEpisodeAlphabet ne group (orderedSupportNames (rosterSupportOrder life)) (rosterActivation life)
      (\actor, _ => outside (renameForward (currentNameBijection (endpointRenaming inputs)) actor))

    0 omitInvalid : (group : DecodeClass name) -> Not (ValidClass group) ->
      classWord (classEquality @{ne}) fst group (roots ++ controls ++ births ++ episodes) = []
    omitInvalid group outside = classJoin ne group roots controls births episodes
      (omitRoot group (\same => outside (replace {p = ValidClass} same RootInputClass)))
      (omitControls group (\kind, actor, same => outside (replace {p = ValidClass} same (controlClassValid kind actor))))
      (omitBirths group (\actor, same => outside (replace {p = ValidClass} same (ChildBirthClass actor))))
      (omitEpisodes group (\actor, same => outside (replace {p = ValidClass} same (EpisodeActorClass actor))))

    0 controlProjection : (kind : Bool) -> (actor : name) ->
      classWord (classEquality @{ne}) fst (controlClass kind actor) (roots ++ controls ++ births ++ episodes) =
      classWord (classEquality @{ne}) fst (controlClass kind actor) physical
    controlProjection kind actor = trans (classJoin ne (controlClass kind actor) roots controls births episodes
      (omitRoot (controlClass kind actor) (rootMiss kind))
      (rightControlClass ne ke protocol right events (rightChronologyScan (retainedBirthChronologies orchestration))
        (MkCanonicalizationPremises (nativeRightReplay capital)) reduction (nativeRightUnique capital) kind actor)
      (omitBirths (controlClass kind actor) (birthMiss kind)) (omitEpisodes (controlClass kind actor) (lifeMiss kind)))
      (appendNilRightNeutral (classWord (classEquality @{ne}) fst (controlClass kind actor) physical))
      where
        0 rootMiss : (k : Bool) -> Not (rootClass = controlClass k actor)
        rootMiss False = offTag rootClass (controlClass False actor) Refl
        rootMiss True = offTag rootClass (controlClass True actor) Refl
        0 birthMiss : (k : Bool) -> (child : name) -> Not (birthClass child = controlClass k actor)
        birthMiss False child = offTag (birthClass child) (controlClass False actor) Refl
        birthMiss True child = offTag (birthClass child) (controlClass True actor) Refl
        0 lifeMiss : (k : Bool) -> (owner : name) -> Not (activationClass owner = controlClass k actor)
        lifeMiss False owner = offTag (activationClass owner) (controlClass False actor) Refl
        lifeMiss True owner = offTag (activationClass owner) (controlClass True actor) Refl

    0 dispatch : (group : DecodeClass name) -> ValidClass group ->
      classWord (classEquality @{ne}) fst group (roots ++ controls ++ births ++ episodes) = classWord (classEquality @{ne}) fst group physical
    dispatch _ RootInputClass = trans (classJoin ne rootClass roots controls births episodes
        (trans (homogeneousClassAll ne rootClass (rootProjection ne right)) (sym (reducedRootClassWord ne reduction)))
        (omitControls rootClass (\kind, actor => case kind of
          False => offTag (controlClass False actor) rootClass Refl
          True => offTag (controlClass True actor) rootClass Refl))
        (omitBirths rootClass (\actor => offTag (birthClass actor) rootClass Refl))
        (omitEpisodes rootClass (\actor => offTag (activationClass actor) rootClass Refl)))
      (appendNilRightNeutral (classWord (classEquality @{ne}) fst rootClass physical))
    dispatch _ (ChildBirthClass actor) = trans (classJoin ne (birthClass actor) roots controls births episodes
        (omitRoot (birthClass actor) (offTag rootClass (birthClass actor) Refl))
        (omitControls (birthClass actor) (\kind, other => case kind of
          False => offTag (controlClass False other) (birthClass actor) Refl
          True => offTag (controlClass True other) (birthClass actor) Refl))
        (rightBirthClass ne ke protocol right events (rightChronologyScan (retainedBirthChronologies orchestration))
          (MkCanonicalizationPremises (nativeRightReplay capital)) reduction (nativeRightUnique capital) actor)
        (omitEpisodes (birthClass actor) (\other => offTag (activationClass other) (birthClass actor) Refl)))
      (appendNilRightNeutral (classWord (classEquality @{ne}) fst (birthClass actor) physical))
    dispatch _ (ChildRetireClass actor) = controlProjection False actor
    dispatch _ (ChildRemoveClass actor) = controlProjection True actor
    dispatch _ (EpisodeActorClass actor) = classJoin ne (activationClass actor) roots controls births episodes
      (omitRoot (activationClass actor) (offTag rootClass (activationClass actor) Refl))
      (omitControls (activationClass actor) (\kind, other => case kind of
        False => offTag (controlClass False other) (activationClass actor) Refl
        True => offTag (controlClass True other) (activationClass actor) Refl))
      (omitBirths (activationClass actor) (\other => offTag (birthClass other) (activationClass actor) Refl))
      (rightEpisodeClass ne ke protocol inputs capital life reduction actor)

public export
data DecodedReferenceWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, end : SystemState name key value world error} ->
  List (GuardSlot name key world error value) -> Transitions initial end -> Type where
  DecodedNoSlots : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
    (0 word : CanonicalWord ne ke [] trace) -> DecodedReferenceWord ne ke [] trace
  DecodedSlots : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {initial, end : SystemState name key value world error} -> {trace : Transitions initial end} ->
    {first : GuardSlot name key world error value} -> {rest : List (GuardSlot name key world error value)} ->
    (ids : List Nat) -> (0 permutation : Reorders (numberSlots 0 (length (first :: rest))) ids) ->
    (0 word : CanonicalWord ne ke (map (slotLabel first rest) ids) trace) ->
    (0 classOrder : (group : DecodeClass name) ->
      classWord (classEquality @{ne}) (fst . classedID first rest) group (numberSlots 0 (length (first :: rest))) =
      classWord (classEquality @{ne}) (fst . classedID first rest) group ids) ->
    DecodedReferenceWord ne ke (first :: rest) trace

private
0 noClassMeansEmpty : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, end : SystemState name key value world error} -> (trace : Transitions initial end) ->
  ((query : DecodeClass name) -> classWord (classEquality @{ne}) fst query (classedNativeWord ne trace) = []) ->
  physicalActionWord trace = []
noClassMeansEmpty ne NoTransitions empty = Refl
noClassMeansEmpty ne (MoreTransitions {first} step rest) empty = void (headCannotVanish
  (trans (sym (rewrite classIncluded ne fst headClass (headClass, transitionAction step) Refl in Refl)) (empty headClass)))
  where
    0 headClass : DecodeClass name
    headClass = classifyNative ne first (transitionAction step)
    0 headCannotVanish : {a : Type} -> {x : a} -> {xs : List a} -> Not (x :: xs = [])
    headCannotVanish Refl impossible

||| Existence of a complete numbered decoding is unconditional. The witness
||| is the actual Lemma-72 tape; its dictionary-aligned certificate is not a
||| second guessed replay of its action labels.
export
0 decodeReferenceReduction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} ->
  (right : Transitions initial endR) -> (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke right) ->
  DecodedReferenceWord ne ke (commonGuardSlots ne roster) (reducedTrace reduction)
decodeReferenceReduction {name} {key} {world} {error} {value} ne ke protocol right inputs roster capital reduction =
  finish (commonGuardSlots ne roster) Refl
  where
    0 finish : (slots : List (GuardSlot name key world error value)) -> commonGuardSlots ne roster = slots ->
      DecodedReferenceWord ne ke slots (reducedTrace reduction)
    finish [] empty = DecodedNoSlots (replace {p = \actions => CanonicalWord ne ke actions (reducedTrace reduction)}
      (noClassMeansEmpty ne (reducedTrace reduction) (\query => sym (trans
        (sym (cong (classWord (classEquality @{ne}) fst query . map classedSlot) empty))
        (commonAlphabetRightProjection ne ke protocol right inputs roster capital reduction query))))
      (physicalCanonicalWord (replayAligned (chainReplayCapital (reducedPremises reduction)))))
    finish (first :: rest) exact = case decodeRosterByPhysicalClasses ne first rest (reducedTrace reduction)
      (\query => trans (sym (cong (classWord (classEquality @{ne}) fst query . map classedSlot) exact))
        (commonAlphabetRightProjection ne ke protocol right inputs roster capital reduction query)) of
      (ids ** (reorder, labelled, preserves)) => DecodedSlots ids reorder
        (replace {p = \actions => CanonicalWord ne ke actions (reducedTrace reduction)} (sym labelled)
          (physicalCanonicalWord (replayAligned (chainReplayCapital (reducedPremises reduction))))) preserves
