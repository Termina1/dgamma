module DGamma.CP5CanonicalPhysicalClasses

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalInterleavingDecode
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalLifecycleDecode
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedCatalogue
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinct classifiers for root inputs, generated birth owners, each kind
||| of generated control on an owner, and each owner's activation. The
||| action/component remains literal and does not require decidable equality.
public export
DecodeClass : Type -> Type
DecodeClass name = (Nat, Maybe name)

public export
rootClass : {name : Type} -> DecodeClass name
rootClass = (0, Nothing)

public export
birthClass : {name : Type} -> name -> DecodeClass name
birthClass actor = (1, Just actor)

public export
controlClass : {name : Type} -> Bool -> name -> DecodeClass name
controlClass False actor = (2, Just actor)
controlClass True actor = (3, Just actor)

public export
activationClass : {name : Type} -> name -> DecodeClass name
activationClass actor = (4, Just actor)

public export
classEquality : {name : Type} -> DecEq name => DecEq (DecodeClass name)
classEquality = %search

public export
classifyNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> SystemState name key value world error -> Action name key value world error -> DecodeClass name
classifyNative ne cut (OInsert _ Root _) = rootClass
classifyNative ne cut (OInsert actor (ChildOf _) _) = birthClass actor
classifyNative ne cut (ORetire actor) = if rootCommand ne cut (ORetire actor) then rootClass else controlClass False actor
classifyNative ne cut (ORemove actor) = if rootCommand ne cut (ORemove actor) then rootClass else controlClass True actor
classifyNative ne cut (LBegin actor) = activationClass actor
classifyNative ne cut (LAdvance actor) = activationClass actor
classifyNative ne cut (LDivert actor) = activationClass actor
classifyNative ne cut (LLeave actor) = activationClass actor
classifyNative ne cut (LUnload actor) = activationClass actor

public export
classifySlot : {name, key, world, error : Type} -> {value : key -> Type} -> GuardSlot name key world error value -> DecodeClass name
classifySlot (MkGuardSlot RootInputSlot _ _) = rootClass
classifySlot (MkGuardSlot (RegistrationSlot _ _) _ action) = birthClass (actionOwner action)
classifySlot (MkGuardSlot GeneratedControlSlot _ (ORetire actor)) = controlClass False actor
classifySlot (MkGuardSlot GeneratedControlSlot _ (ORemove actor)) = controlClass True actor
classifySlot (MkGuardSlot GeneratedControlSlot _ action) = activationClass (actionOwner action)
classifySlot (MkGuardSlot (ActivationSlot _) _ action) = activationClass (actionOwner action)

public export
0 classedNativeWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> Transitions first end ->
  List (DecodeClass name, Action name key value world error)
classedNativeWord ne NoTransitions = []
classedNativeWord ne (MoreTransitions {first} step rest) =
  (classifyNative ne first (transitionAction step), transitionAction step) :: classedNativeWord ne rest

export
0 dropNativeClasses : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  map snd (classedNativeWord ne trace) = physicalActionWord trace
dropNativeClasses ne NoTransitions = Refl
dropNativeClasses ne (MoreTransitions step rest) = cong (transitionAction step ::) (dropNativeClasses ne rest)

private
0 rootClassifies : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> (action : Action name key value world error) ->
  rootCommand ne cut action = True -> classifyNative ne cut action = rootClass
rootClassifies ne cut (OInsert _ Root _) _ = Refl
rootClassifies ne cut (OInsert _ (ChildOf _) _) Refl impossible
rootClassifies ne cut (ORetire _) seen = rewrite seen in Refl
rootClassifies ne cut (ORemove _) seen = rewrite seen in Refl
rootClassifies ne cut (LBegin _) Refl impossible
rootClassifies ne cut (LAdvance _) Refl impossible
rootClassifies ne cut (LDivert _) Refl impossible
rootClassifies ne cut (LLeave _) Refl impossible
rootClassifies ne cut (LUnload _) Refl impossible

private
0 successorNotZero : {n : Nat} -> Not (S n = 0)
successorNotZero Refl impossible

private
0 notRootClassifies : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> (action : Action name key value world error) ->
  rootCommand ne cut action = False -> Not (classifyNative ne cut action = rootClass)
notRootClassifies ne cut (OInsert _ Root _) Refl impossible
notRootClassifies ne cut (OInsert _ (ChildOf _) _) _ exact = successorNotZero (cong fst exact)
notRootClassifies ne cut (ORetire _) seen exact = successorNotZero (cong fst (trans (sym (rewrite seen in Refl)) exact))
notRootClassifies ne cut (ORemove _) seen exact = successorNotZero (cong fst (trans (sym (rewrite seen in Refl)) exact))
notRootClassifies ne cut (LBegin _) _ exact = successorNotZero (cong fst exact)
notRootClassifies ne cut (LAdvance _) _ exact = successorNotZero (cong fst exact)
notRootClassifies ne cut (LDivert _) _ exact = successorNotZero (cong fst exact)
notRootClassifies ne cut (LLeave _) _ exact = successorNotZero (cong fst exact)
notRootClassifies ne cut (LUnload _) _ exact = successorNotZero (cong fst exact)

export
0 classIncluded : {name, a : Type} -> (ne : DecEq name) -> (classify : a -> DecodeClass name) ->
  (group : DecodeClass name) -> (item : a) -> classify item = group -> classMember (classEquality @{ne}) classify group item = True
classIncluded ne classify group item same with (decEq @{classEquality @{ne}} (classify item) group)
  classIncluded ne classify group item same | Yes _ = Refl
  classIncluded ne classify group item same | No distinct = void (distinct same)

export
0 classExcluded : {name, a : Type} -> (ne : DecEq name) -> (classify : a -> DecodeClass name) ->
  (group : DecodeClass name) -> (item : a) -> Not (classify item = group) -> classMember (classEquality @{ne}) classify group item = False
classExcluded ne classify group item distinct with (decEq @{classEquality @{ne}} (classify item) group)
  classExcluded ne classify group item distinct | Yes same = void (distinct same)
  classExcluded ne classify group item distinct | No _ = Refl

||| The physical root class is the actual literal orchestration projection,
||| including the root status of controls at their source cuts.
export
0 nativeRootClassWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  classWord (classEquality @{ne}) fst rootClass (classedNativeWord ne trace) = map (rootClass,) (rootProjection ne trace)
nativeRootClassWord ne NoTransitions = Refl
nativeRootClassWord {name} {key} {world} {error} {value} ne (MoreTransitions {first} step rest) =
  observe (rootCommand ne first (transitionAction step)) Refl
  where
    0 observe : (isInput : Bool) -> rootCommand ne first (transitionAction step) = isInput ->
      classWord (classEquality @{ne}) fst rootClass (classedNativeWord ne (MoreTransitions step rest)) =
        map (rootClass,) (rootProjection ne (MoreTransitions step rest))
    observe False exact = rewrite classExcluded ne fst rootClass (classifyNative ne first (transitionAction step), transitionAction step)
        (notRootClassifies ne first (transitionAction step) exact) in
      rewrite exact in nativeRootClassWord ne rest
    observe True exact = rewrite classIncluded ne fst rootClass (classifyNative ne first (transitionAction step), transitionAction step)
        (rootClassifies ne first (transitionAction step) exact) in
      rewrite exact in cong2 (::) (cong (, transitionAction step) (rootClassifies ne first (transitionAction step) exact))
        (nativeRootClassWord ne rest)

private
0 lifeClassifies : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> (action : Action name key value world error) ->
  isLifecycleAction action = True -> classifyNative ne cut action = activationClass (actionOwner action)
lifeClassifies ne cut (OInsert _ _ _) Refl impossible
lifeClassifies ne cut (ORetire _) Refl impossible
lifeClassifies ne cut (ORemove _) Refl impossible
lifeClassifies ne cut (LBegin _) _ = Refl
lifeClassifies ne cut (LAdvance _) _ = Refl
lifeClassifies ne cut (LDivert _) _ = Refl
lifeClassifies ne cut (LLeave _) _ = Refl
lifeClassifies ne cut (LUnload _) _ = Refl

private
0 zeroNotFour : Not (the Nat 0 = 4)
zeroNotFour Refl impossible

private
0 notLifeClassifies : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> (actor : name) -> (action : Action name key value world error) ->
  isLifecycleAction action = False -> Not (classifyNative ne cut action = activationClass actor)
notLifeClassifies ne cut actor (OInsert _ Root _) _ exact = zeroNotFour (cong fst exact)
notLifeClassifies ne cut actor (OInsert _ (ChildOf _) _) _ exact = oneNotFour (cong fst exact)
  where
    0 oneNotFour : Not (the Nat 1 = 4)
    oneNotFour Refl impossible
notLifeClassifies {name} {key} {world} {error} {value} ne cut actor (ORetire other) _ exact =
  inspect (rootCommand ne cut (the (Action name key value world error) (ORetire other))) Refl exact
  where
    0 inspect : (seen : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORetire other)) = seen ->
      Not (classifyNative ne cut (the (Action name key value world error) (ORetire other)) = activationClass actor)
    inspect True root = rewrite root in \same => zeroNotFour (cong fst same)
    inspect False root = rewrite root in \same => twoNotFour (cong fst same)
      where
        0 twoNotFour : Not (the Nat 2 = 4)
        twoNotFour Refl impossible
notLifeClassifies {name} {key} {world} {error} {value} ne cut actor (ORemove other) _ exact =
  inspect (rootCommand ne cut (the (Action name key value world error) (ORemove other))) Refl exact
  where
    0 inspect : (seen : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORemove other)) = seen ->
      Not (classifyNative ne cut (the (Action name key value world error) (ORemove other)) = activationClass actor)
    inspect True root = rewrite root in \same => zeroNotFour (cong fst same)
    inspect False root = rewrite root in \same => threeNotFour (cong fst same)
      where
        0 threeNotFour : Not (the Nat 3 = 4)
        threeNotFour Refl impossible
notLifeClassifies ne cut actor (LBegin _) Refl impossible
notLifeClassifies ne cut actor (LAdvance _) Refl impossible
notLifeClassifies ne cut actor (LDivert _) Refl impossible
notLifeClassifies ne cut actor (LLeave _) Refl impossible
notLifeClassifies ne cut actor (LUnload _) Refl impossible

||| Native classification recovers precisely the entire per-owner lifecycle
||| stream, not the action labels of any other actor at the same rank.
export
0 nativeLifecycleClassWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  classWord (classEquality @{ne}) fst (activationClass actor) (classedNativeWord ne trace) =
    map (activationClass actor,) (ownedLifecycleWord ne actor trace)
nativeLifecycleClassWord ne actor NoTransitions = Refl
nativeLifecycleClassWord {name} {key} {world} {error} {value} ne actor (MoreTransitions {first} step rest) =
  observe (isLifecycleAction (transitionAction step)) Refl (decEq @{ne} actor (actionOwner (transitionAction step))) Refl
  where
    0 observe : (life : Bool) -> isLifecycleAction (transitionAction step) = life ->
      (same : Dec (actor = actionOwner (transitionAction step))) -> decEq @{ne} actor (actionOwner (transitionAction step)) = same ->
      classWord (classEquality @{ne}) fst (activationClass actor) (classedNativeWord ne (MoreTransitions step rest)) =
        map (activationClass actor,) (ownedLifecycleWord ne actor (MoreTransitions step rest))
    observe False no _ _ = rewrite classExcluded ne fst (activationClass actor) (classifyNative ne first (transitionAction step), transitionAction step)
        (notLifeClassifies ne first actor (transitionAction step) no) in
      rewrite no in nativeLifecycleClassWord ne actor rest
    observe True life (No different) exact = rewrite classExcluded ne fst (activationClass actor)
        (classifyNative ne first (transitionAction step), transitionAction step)
        (\same => different (sym (justInjective (cong snd (trans (sym (lifeClassifies ne first (transitionAction step) life)) same))))) in
      rewrite life in rewrite exact in nativeLifecycleClassWord ne actor rest
    observe True life (Yes same) exact =
      let match = trans (lifeClassifies ne first (transitionAction step) life) (cong activationClass (sym same)) in
      rewrite classIncluded ne fst (activationClass actor) (classifyNative ne first (transitionAction step), transitionAction step) match in
      rewrite life in rewrite exact in cong2 (::) (cong (, transitionAction step) match) (nativeLifecycleClassWord ne actor rest)

public export
classedSlot : {name, key, world, error : Type} -> {value : key -> Type} -> GuardSlot name key world error value ->
  (DecodeClass name, Action name key value world error)
classedSlot slot = (classifySlot slot, slotAction slot)

public export
classedID : {name, key, world, error : Type} -> {value : key -> Type} ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) -> Nat ->
  (DecodeClass name, Action name key value world error)
classedID first rest i = (fstClass (slotAt (first :: rest) i), slotLabel first rest i)
  where
    fstClass : Maybe (GuardSlot name key world error value) -> DecodeClass name
    fstClass Nothing = classifySlot first
    fstClass (Just slot) = classifySlot slot

private
0 mapCongruent : {a, b : Type} -> (xs : List a) -> {f, g : a -> b} ->
  ((item : a) -> f item = g item) -> map f xs = map g xs
mapCongruent [] _ = Refl
mapCongruent (head :: tail) same = cong2 (::) (same head) (mapCongruent tail same)

private
0 numberSucc : (start, count : Nat) -> numberSlots (S start) count = map S (numberSlots start count)
numberSucc start 0 = Refl
numberSucc start (S n) = cong (S start ::) (numberSucc (S start) n)

private
useSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (fallback : GuardSlot name key world error value) -> List (GuardSlot name key world error value) -> Nat ->
  (DecodeClass name, Action name key value world error)
useSlot fallback [] _ = classedSlot fallback
useSlot fallback (head :: _) Z = classedSlot head
useSlot fallback (_ :: rest) (S i) = useSlot fallback rest i

private
0 useSlotLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (fallback : GuardSlot name key world error value) -> (rows : List (GuardSlot name key world error value)) -> (i : Nat) ->
  (seen : Maybe (GuardSlot name key world error value)) -> slotAt rows i = seen ->
  useSlot fallback rows i = maybe (classedSlot fallback) classedSlot seen
useSlotLookup fallback [] i Nothing _ = Refl
useSlotLookup fallback [] i (Just _) Refl impossible
useSlotLookup fallback (head :: _) Z Nothing Refl impossible
useSlotLookup fallback (head :: _) Z (Just row) seen = cong classedSlot (justInjective seen)
useSlotLookup fallback (_ :: rest) (S i) seen found = useSlotLookup fallback rest i seen found

private
0 numbersReadRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (fallback : GuardSlot name key world error value) -> (rows : List (GuardSlot name key world error value)) ->
  map (useSlot fallback rows) (numberSlots 0 (length rows)) = map classedSlot rows
numbersReadRoster fallback [] = Refl
numbersReadRoster fallback (head :: rest) = cong (classedSlot head ::)
  (trans (cong (map (useSlot fallback (head :: rest))) (numberSucc 0 (length rest)))
    (trans (mapFusion (useSlot fallback (head :: rest)) S (numberSlots 0 (length rest)))
      (trans (mapCongruent (numberSlots 0 (length rest))
        {f = useSlot fallback (head :: rest) . S} {g = useSlot fallback rest} (\_ => Refl))
        (numbersReadRoster fallback rest))))

export
0 classedIDsReadRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  map (classedID first rest) (numberSlots 0 (length (first :: rest))) = map classedSlot (first :: rest)
classedIDsReadRoster {name} {key} {world} {error} {value} first rest = trans
  (mapCongruent (numberSlots 0 (length (first :: rest))) exact) (numbersReadRoster first (first :: rest))
  where
    0 exact : (i : Nat) -> classedID first rest i = useSlot first (first :: rest) i
    exact i = observe (slotAt (first :: rest) i) Refl
      where
        0 observe : (seen : Maybe (GuardSlot name key world error value)) -> slotAt (first :: rest) i = seen ->
          classedID first rest i = useSlot first (first :: rest) i
        observe Nothing found = trans (rewrite found in Refl) (sym (useSlotLookup first (first :: rest) i Nothing found))
        observe (Just row) found = trans (rewrite found in Refl) (sym (useSlotLookup first (first :: rest) i (Just row) found))

||| Glue an exhaustive physical/class alphabet match to the checked source's
||| exact occurrence labels. The resulting IDs enumerate the whole alphabet,
||| retain each class's order and include the actual edge at every ordinal.
export
0 decodeRosterInterleaving : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  {initial, end : SystemState name key value world error} -> (trace : Transitions initial end) ->
  ((group : DecodeClass name) ->
    map (classedID first rest) (classWord (classEquality @{ne}) (fst . classedID first rest) group (numberSlots 0 (length (first :: rest)))) =
      classWord (classEquality @{ne}) fst group (classedNativeWord ne trace)) ->
  (ids : List Nat ** (Reorders (numberSlots 0 (length (first :: rest))) ids,
    map (slotLabel first rest) ids = physicalActionWord trace,
    (group : DecodeClass name) -> classWord (classEquality @{ne}) (fst . classedID first rest) group (numberSlots 0 (length (first :: rest))) =
      classWord (classEquality @{ne}) (fst . classedID first rest) group ids))
decodeRosterInterleaving ne first rest trace projections =
  case decodeClassInterleaving (classEquality @{ne}) (fst . classedID first rest) fst (classedID first rest)
    (numberSlots 0 (length (first :: rest))) (numberSlotsDistinct 0 (length (first :: rest))) (classedNativeWord ne trace) projections of
    MkDecodedInterleaving ids reordered labelled preserved =>
      (ids ** (reordered, trans (sym (mapFusion snd (classedID first rest) ids))
        (trans (cong (map snd) labelled) (dropNativeClasses ne trace)), preserved))

private
0 classedFilterCoherent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (group : DecodeClass name) -> (first : GuardSlot name key world error value) ->
  (rest : List (GuardSlot name key world error value)) -> (ids : List Nat) ->
  map (classedID first rest) (classWord (classEquality @{ne}) (fst . classedID first rest) group ids) =
  classWord (classEquality @{ne}) fst group (map (classedID first rest) ids)
classedFilterCoherent ne group first rest [] = Refl
classedFilterCoherent {name} {key} {world} {error} {value} ne group first rest (i :: ids) =
  observe (classMember (classEquality @{ne}) fst group (classedID first rest i)) Refl
  where
    0 sameTest : classMember (classEquality @{ne}) (fst . classedID first rest) group i =
      classMember (classEquality @{ne}) fst group (classedID first rest i)
    sameTest = case decEq @{classEquality @{ne}} (fst (classedID first rest i)) group of
      Yes same => trans (classIncluded ne (fst . classedID first rest) group i same)
        (sym (classIncluded ne fst group (classedID first rest i) same))
      No distinct => trans (classExcluded ne (fst . classedID first rest) group i distinct)
        (sym (classExcluded ne fst group (classedID first rest i) distinct))

    0 observe : (kept : Bool) -> classMember (classEquality @{ne}) fst group (classedID first rest i) = kept ->
      map (classedID first rest) (classWord (classEquality @{ne}) (fst . classedID first rest) group (i :: ids)) =
      classWord (classEquality @{ne}) fst group (map (classedID first rest) (i :: ids))
    observe False skipped = rewrite trans sameTest skipped in rewrite skipped in classedFilterCoherent ne group first rest ids
    observe True included = rewrite trans sameTest included in rewrite included in
      cong (classedID first rest i ::) (classedFilterCoherent ne group first rest ids)

||| Supply the exhaustive comparisons on concrete slot labels, avoiding any
||| numbered-slot computation in the native source projection proofs.
export
0 decodeRosterByPhysicalClasses : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  {initial, end : SystemState name key value world error} -> (trace : Transitions initial end) ->
  ((group : DecodeClass name) ->
    classWord (classEquality @{ne}) fst group (map classedSlot (first :: rest)) =
      classWord (classEquality @{ne}) fst group (classedNativeWord ne trace)) ->
  (ids : List Nat ** (Reorders (numberSlots 0 (length (first :: rest))) ids,
    map (slotLabel first rest) ids = physicalActionWord trace,
    (group : DecodeClass name) -> classWord (classEquality @{ne}) (fst . classedID first rest) group (numberSlots 0 (length (first :: rest))) =
      classWord (classEquality @{ne}) (fst . classedID first rest) group ids))
decodeRosterByPhysicalClasses ne first rest trace exact = decodeRosterInterleaving ne first rest trace
  (\group => trans (classedFilterCoherent ne group first rest (numberSlots 0 (length (first :: rest))))
    (trans (cong (classWord (classEquality @{ne}) fst group) (classedIDsReadRoster first rest)) (exact group)))

private
0 birthShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cut : SystemState name key value world error) -> (actor : name) -> (action : Action name key value world error) ->
  classifyNative ne cut action = birthClass actor ->
  (parent : name ** component : Component key value world error ** action = OInsert actor (ChildOf parent) component)
birthShape ne cut actor (OInsert _ Root _) exact = void (successorNotZero (sym (cong fst exact)))
birthShape ne cut actor (OInsert child (ChildOf parent) component) exact =
  (parent ** component ** cong (\n => OInsert n (ChildOf parent) component) (justInjective (cong snd exact)))
birthShape {name} {key} {world} {error} {value} ne cut actor (ORetire other) exact =
  inspect (rootCommand ne cut (the (Action name key value world error) (ORetire other))) Refl exact
  where
    0 inspect : (seen : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORetire other)) = seen ->
      classifyNative ne cut (the (Action name key value world error) (ORetire other)) = birthClass actor ->
      (parent : name ** component : Component key value world error ** ORetire other = OInsert actor (ChildOf parent) component)
    inspect True root same = void (successorNotZero (sym (cong fst (trans (sym (rewrite root in Refl)) same))))
    inspect False root same = void (notTwoOne (cong fst (trans (sym (rewrite root in Refl)) same)))
      where
        0 notTwoOne : Not (the Nat 2 = 1)
        notTwoOne Refl impossible
birthShape {name} {key} {world} {error} {value} ne cut actor (ORemove other) exact =
  inspect (rootCommand ne cut (the (Action name key value world error) (ORemove other))) Refl exact
  where
    0 inspect : (seen : Bool) -> rootCommand ne cut (the (Action name key value world error) (ORemove other)) = seen ->
      classifyNative ne cut (the (Action name key value world error) (ORemove other)) = birthClass actor ->
      (parent : name ** component : Component key value world error ** ORemove other = OInsert actor (ChildOf parent) component)
    inspect True root same = void (successorNotZero (sym (cong fst (trans (sym (rewrite root in Refl)) same))))
    inspect False root same = void (disjoint (cong fst (trans (sym (rewrite root in Refl)) same)))
      where
        0 disjoint : Not (the Nat 3 = 1)
        disjoint Refl impossible
birthShape ne cut actor (LBegin _) same = void (lifeNotBirth (cong fst same))
  where
    0 lifeNotBirth : Not (the Nat 4 = 1)
    lifeNotBirth Refl impossible
birthShape ne cut actor (LAdvance _) same = void (lifeNotBirth (cong fst same))
  where
    0 lifeNotBirth : Not (the Nat 4 = 1)
    lifeNotBirth Refl impossible
birthShape ne cut actor (LDivert _) same = void (lifeNotBirth (cong fst same))
  where
    0 lifeNotBirth : Not (the Nat 4 = 1)
    lifeNotBirth Refl impossible
birthShape ne cut actor (LLeave _) same = void (lifeNotBirth (cong fst same))
  where
    0 lifeNotBirth : Not (the Nat 4 = 1)
    lifeNotBirth Refl impossible
birthShape ne cut actor (LUnload _) same = void (lifeNotBirth (cong fst same))
  where
    0 lifeNotBirth : Not (the Nat 4 = 1)
    lifeNotBirth Refl impossible

private
0 prefixGeneratedBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, end : SystemState name key value world error} -> {tail : Transitions cut end} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (step : Transition first cut) -> LocatedGeneratedRegistration actor parent component tail ->
  LocatedGeneratedRegistration actor parent component (MoreTransitions step tail)
prefixGeneratedBirth step (MkLocatedGeneratedRegistration before afterState history insert rest label exact) =
  MkLocatedGeneratedRegistration before afterState (MoreTransitions step history) insert rest label (cong (MoreTransitions step) exact)

export
0 classIncludedReflects : {name, a : Type} -> (ne : DecEq name) -> (classify : a -> DecodeClass name) ->
  (group : DecodeClass name) -> (item : a) -> classMember (classEquality @{ne}) classify group item = True -> classify item = group
classIncludedReflects ne classify group item flag with (decEq @{classEquality @{ne}} (classify item) group)
  classIncludedReflects ne classify group item flag | Yes exact = exact
  classIncludedReflects ne classify group item Refl | No _ impossible

private
0 nativeBirthClassMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> {row : (DecodeClass name, Action name key value world error)} ->
  Elem row (classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne trace)) ->
  (parent : name ** component : Component key value world error **
    (LocatedGeneratedRegistration actor parent component trace, row = (birthClass actor, OInsert actor (ChildOf parent) component)))
nativeBirthClassMember ne actor NoTransitions none = void (uninhabited none)
nativeBirthClassMember {name} {key} {world} {error} {value} ne actor (MoreTransitions {first} step rest) {row} member =
  observe (classMember (classEquality @{ne}) fst (birthClass actor) (classifyNative ne first (transitionAction step), transitionAction step)) Refl member
  where
    0 move : (parent : name ** component : Component key value world error **
      (LocatedGeneratedRegistration actor parent component rest, row = (birthClass actor, OInsert actor (ChildOf parent) component))) ->
      (parent : name ** component : Component key value world error **
      (LocatedGeneratedRegistration actor parent component (MoreTransitions step rest), row = (birthClass actor, OInsert actor (ChildOf parent) component)))
    move (parent ** component ** (birth, exact)) = (parent ** component ** (prefixGeneratedBirth step birth, exact))

    0 atHead : {head : (DecodeClass name, Action name key value world error)} ->
      head = (classifyNative ne first (transitionAction step), transitionAction step) ->
      classifyNative ne first (transitionAction step) = birthClass actor ->
      (parent : name ** component : Component key value world error **
      (LocatedGeneratedRegistration actor parent component (MoreTransitions step rest), head = (birthClass actor, OInsert actor (ChildOf parent) component)))
    atHead stepRow same = case birthShape ne first actor (transitionAction step) same of
      (parent ** component ** label) => (parent ** component ** (MkLocatedGeneratedRegistration first _ NoTransitions step rest label Refl,
        trans stepRow (cong2 (,) same label)))

    0 observe : (kept : Bool) -> classMember (classEquality @{ne}) fst (birthClass actor)
        (classifyNative ne first (transitionAction step), transitionAction step) = kept ->
      Elem row (classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne (MoreTransitions step rest))) ->
      (parent : name ** component : Component key value world error **
      (LocatedGeneratedRegistration actor parent component (MoreTransitions step rest), row = (birthClass actor, OInsert actor (ChildOf parent) component)))
    observe False no found = move (nativeBirthClassMember ne actor rest (replace {p = Elem row} (skip no) found))
      where
        0 skip : classMember (classEquality @{ne}) fst (birthClass actor) (classifyNative ne first (transitionAction step), transitionAction step) = False ->
          classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne (MoreTransitions step rest)) =
          classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne rest)
        skip omitted = rewrite omitted in Refl
    observe True yes found = checkHere (replace {p = Elem row} (keep yes) found)
      where
        0 keep : classMember (classEquality @{ne}) fst (birthClass actor) (classifyNative ne first (transitionAction step), transitionAction step) = True ->
          classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne (MoreTransitions step rest)) =
          (classifyNative ne first (transitionAction step), transitionAction step) :: classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne rest)
        keep included = rewrite included in Refl

        0 checkHere : {picked : (DecodeClass name, Action name key value world error)} -> Elem picked
          ((classifyNative ne first (transitionAction step), transitionAction step) ::
            classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne rest)) ->
          (parent : name ** component : Component key value world error **
          (LocatedGeneratedRegistration actor parent component (MoreTransitions step rest), picked = (birthClass actor, OInsert actor (ChildOf parent) component)))
        checkHere Here = atHead Refl (classIncludedReflects ne fst (birthClass actor)
          (classifyNative ne first (transitionAction step), transitionAction step) yes)
        checkHere (There later) = case nativeBirthClassMember ne actor rest later of
          (parent ** component ** (birth, exact)) => (parent ** component ** (prefixGeneratedBirth step birth, exact))

private
0 prefixLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, end : SystemState name key value world error} -> {tail : Transitions cut end} ->
  {action : Action name key value world error} -> (step : Transition first cut) -> LocatedActionOccurrence action tail ->
  LocatedActionOccurrence action (MoreTransitions step tail)
prefixLocated step (MkLocatedActionOccurrence before afterState history picked rest label exact) =
  MkLocatedActionOccurrence before afterState (MoreTransitions step history) picked rest label (cong (MoreTransitions step) exact)

private
0 prefixLocatedOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, end : SystemState name key value world error} -> {tail : Transitions cut end} ->
  {action : Action name key value world error} -> (step : Transition first cut) -> (found : LocatedActionOccurrence action tail) ->
  locatedActionOrdinal (prefixLocated step found) = S (locatedActionOrdinal found)
prefixLocatedOrdinal step (MkLocatedActionOccurrence _ _ _ _ _ _ _) = Refl

private
0 tailUniqueBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, cut, end : SystemState name key value world error} ->
  (step : Transition first cut) -> {tail : Transitions cut end} ->
  UniqueRawNameInsertions name key world error value ne ke (MoreTransitions step tail) ->
  UniqueRawNameInsertions name key world error value ne ke tail
tailUniqueBirths step unique = MkUniqueRawNameInsertions (\actor, p, q, l, r, a, b =>
  injective (trans (sym (prefixLocatedOrdinal step a))
    (trans (uniqueInsertionPosition unique actor p q l r (prefixLocated step a) (prefixLocated step b)) (prefixLocatedOrdinal step b))))

||| A complete generated-birth class is either empty or exactly its single
||| checked physical birth, regardless of component equality decidability.
export
0 nativeBirthClassCensus : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> (actor : name) -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> UniqueRawNameInsertions name key world error value ne ke trace ->
  Either (classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne trace) = [])
    (parent : name ** component : Component key value world error **
      (LocatedGeneratedRegistration actor parent component trace,
       classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne trace) = [(birthClass actor, OInsert actor (ChildOf parent) component)]))
nativeBirthClassCensus ne actor NoTransitions unique = Left Refl
nativeBirthClassCensus {name} {key} {world} {error} {value} ne actor (MoreTransitions {first} step rest) unique =
  observe (classMember (classEquality @{ne}) fst (birthClass actor) (classifyNative ne first (transitionAction step), transitionAction step)) Refl
  where
    0 tailEmpty : (parent : name) -> (component : Component key value world error) ->
      transitionAction step = OInsert actor (ChildOf parent) component ->
      (rows : List (DecodeClass name, Action name key value world error)) ->
      classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne rest) = rows ->
      classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne rest) = []
    tailEmpty parent component atHead [] exact = exact
    tailEmpty parent component atHead (head :: tail) exact =
      case nativeBirthClassMember ne actor rest (replace {p = Elem head} (sym exact) Here) of
        (p ** c ** (alsoBorn, _)) => void (successorNotZero
          (trans (sym (prefixLocatedOrdinal step (generatedRegistrationActionOccurrence alsoBorn)))
            (uniqueInsertionPosition unique actor (ChildOf p) (ChildOf parent) c component
              (prefixLocated step (generatedRegistrationActionOccurrence alsoBorn))
              (MkLocatedActionOccurrence first _ NoTransitions step rest atHead Refl))))

    0 observe : (kept : Bool) -> classMember (classEquality @{ne}) fst (birthClass actor)
        (classifyNative ne first (transitionAction step), transitionAction step) = kept ->
      Either (classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne (MoreTransitions step rest)) = [])
        (parent : name ** component : Component key value world error **
          (LocatedGeneratedRegistration actor parent component (MoreTransitions step rest),
           classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne (MoreTransitions step rest)) =
            [(birthClass actor, OInsert actor (ChildOf parent) component)]))
    observe False no = case nativeBirthClassCensus ne actor rest (tailUniqueBirths step unique) of
      Left absent => Left (rewrite no in absent)
      Right (parent ** component ** (birth, exact)) =>
        Right (parent ** component ** (prefixGeneratedBirth step birth, rewrite no in exact))
    observe True yes = case birthShape ne first actor (transitionAction step)
        (classIncludedReflects ne fst (birthClass actor) (classifyNative ne first (transitionAction step), transitionAction step) yes) of
      (parent ** component ** atHead) =>
        Right (parent ** component ** (MkLocatedGeneratedRegistration first _ NoTransitions step rest atHead Refl,
          rewrite yes in cong2 (::)
            (cong2 (,) (classIncludedReflects ne fst (birthClass actor) (classifyNative ne first (transitionAction step), transitionAction step) yes) atHead)
            (tailEmpty parent component atHead _ Refl)))

private
0 retainClassTail : {g, a : Type} -> (eq : DecEq g) -> (classify : a -> g) -> (group : g) ->
  (head : a) -> (tail : List a) -> {item : a} -> Elem item (classWord eq classify group tail) ->
  Elem item (classWord eq classify group (head :: tail))
retainClassTail eq classify group head tail present with (classMember eq classify group head)
  retainClassTail eq classify group head tail present | False = present
  retainClassTail eq classify group head tail present | True = There present

||| Conversely a checked located birth really consumes its generated-birth
||| class slot. This proof visits the supplied physical prefix, not a search
||| by component label or a presumed equality of birth provenance.
export
0 locatedInNativeBirthClass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration actor parent component trace ->
  Elem (birthClass actor, OInsert actor (ChildOf parent) component)
    (classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne trace))
locatedInNativeBirthClass {name} {key} {world} {error} {value} ne {trace} {actor} {parent} {component}
    (MkLocatedGeneratedRegistration before afterState history insert rest label exact) =
  replace {p = \run => Elem (birthClass actor, OInsert actor (ChildOf parent) component)
    (classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne run))} exact (through history)
  where
    0 through : {start : SystemState name key value world error} -> (prior : Transitions start before) ->
      Elem (birthClass actor, OInsert actor (ChildOf parent) component)
        (classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne (appendTransitions prior (MoreTransitions insert rest))))
    through NoTransitions = rewrite label in
      rewrite classIncluded ne fst (birthClass actor) (birthClass actor, OInsert actor (ChildOf parent) component) Refl in Here
    through (MoreTransitions {first} step later) = retainClassTail (classEquality @{ne}) fst (birthClass actor)
      (classifyNative ne first (transitionAction step), transitionAction step)
      (classedNativeWord ne (appendTransitions later (MoreTransitions insert rest))) (through later)

||| Read the exact native class from a real unique generated birth.
export
0 nativeBirthClassFromLocated : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) -> UniqueRawNameInsertions name key world error value ne ke trace ->
  {actor, parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration actor parent component trace ->
  classWord (classEquality @{ne}) fst (birthClass actor) (classedNativeWord ne trace) = [(birthClass actor, OInsert actor (ChildOf parent) component)]
nativeBirthClassFromLocated {name} {key} {world} {error} {value} ne trace unique {actor} {parent} {component} birth =
  case nativeBirthClassCensus ne actor trace unique of
    Left empty => void (uninhabited (replace {p = Elem (birthClass actor, OInsert actor (ChildOf parent) component)} empty (locatedInNativeBirthClass ne birth)))
    Right (p ** c ** (_, exact)) => trans exact (one (replace {p = Elem (birthClass actor, OInsert actor (ChildOf parent) component)} exact
      (locatedInNativeBirthClass ne birth)))
  where
    0 one : {a : Type} -> {x, y : a} -> Elem x [y] -> [y] = [x]
    one Here = Refl
    one (There none) = void (uninhabited none)

export
0 classedIDPresent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  (i : Nat) -> (slot : GuardSlot name key world error value) -> slotAt (first :: rest) i = Just slot ->
  classedID first rest i = classedSlot slot
classedIDPresent first rest i slot found = rewrite found in Refl
