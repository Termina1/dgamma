module DGamma.CP5CanonicalStableSlotsExact

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalOccurrencePositions
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalScopeOrder
import DGamma.CP5CanonicalStableSibling
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalStableScope
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableSlots
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

private
0 listHeadEqual : {a : Type} -> {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> x = y
listHeadEqual Refl = Refl

private
0 listTailEqual : {a : Type} -> {x, y : a} -> {xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
listTailEqual Refl = Refl

private
0 splitSameLength : {a : Type} -> (xs, ys, endL, endR : List a) -> length xs = length ys ->
  xs ++ endL = ys ++ endR -> (xs = ys, endL = endR)
splitSameLength [] [] endL endR _ same = (Refl, same)
splitSameLength [] (_ :: _) endL endR Refl _ impossible
splitSameLength (_ :: _) [] endL endR Refl _ impossible
splitSameLength (x :: xs) (y :: ys) endL endR lengths same =
  case splitSameLength xs ys endL endR (cong pred lengths) (listTailEqual same) of
    (heads, tails) => (cong2 (::) (listHeadEqual same) heads, tails)

private
0 pathOfAddressInjective : (a, b : BirthAddress) -> pathOfAddress a = pathOfAddress b -> a = b
pathOfAddressInjective (RootAnchor x) (RootAnchor y) same = cong RootAnchor (listHeadEqual (listTailEqual same))
pathOfAddressInjective (RootAnchor x) (GeneratedAnchor p y) same = void (uninhabited (listHeadEqual same))
pathOfAddressInjective (GeneratedAnchor p x) (RootAnchor y) same = void (uninhabited (sym (listHeadEqual same)))
pathOfAddressInjective (GeneratedAnchor p x) (GeneratedAnchor q y) same =
  cong2 GeneratedAnchor (pathOfAddressInjective p q (listTailEqual (listTailEqual same))) (listHeadEqual (listTailEqual same))

private
0 splitOptionalAddress : (lhs, rhs : Maybe BirthAddress) -> (xs, ys : List Nat) ->
  optionalAddress lhs ++ xs = optionalAddress rhs ++ ys -> (lhs = rhs, xs = ys)
splitOptionalAddress Nothing Nothing xs ys same = (Refl, listTailEqual same)
splitOptionalAddress Nothing (Just _) xs ys same = void (uninhabited (listHeadEqual same))
splitOptionalAddress (Just _) Nothing xs ys same = void (uninhabited (sym (listHeadEqual same)))
splitOptionalAddress (Just a) (Just b) xs ys same = case splitSameLength (pathOfAddress a) (pathOfAddress b) xs ys
    (cong pred (listHeadEqual same)) (listTailEqual same) of
  (paths, suffix) => (cong Just (pathOfAddressInjective a b paths), suffix)

private
0 splitLastCopy : (xs, ys : List Nat) -> (i, j : Nat) -> xs ++ [i] = ys ++ [j] -> (xs = ys, i = j)
splitLastCopy xs ys i j same = case splitSameLength xs ys [i] [j] sameLength same of
  (heads, tails) => (heads, listHeadEqual tails)
  where
    0 sameLength : length xs = length ys
    sameLength = cong pred (trans (sym (appendOneLength xs i)) (trans (cong length same) (appendOneLength ys j)))
      where
        0 appendOneLength : (list : List Nat) -> (last : Nat) -> length (list ++ [last]) = S (length list)
        appendOneLength [] last = Refl
        appendOneLength (_ :: rest) last = cong S (appendOneLength rest last)

private
0 classCopyMonotonic : {name : Type} -> (ne : DecEq name) -> (want, head : DecodeClass name) -> (seen : List (DecodeClass name)) ->
  LTE (seenClassCopies ne want seen) (seenClassCopies ne want (head :: seen))
classCopyMonotonic ne want head seen with (decEq @{classEquality @{ne}} want head)
  classCopyMonotonic ne want head seen | Yes _ = lteSuccRight reflexive
  classCopyMonotonic ne want head seen | No _ = reflexive

private
0 classCopyStep : {name : Type} -> (ne : DecEq name) -> (want : DecodeClass name) -> (seen : List (DecodeClass name)) ->
  seenClassCopies ne want (want :: seen) = S (seenClassCopies ne want seen)
classCopyStep ne want seen with (decEq @{classEquality @{ne}} want want)
  classCopyStep ne want seen | Yes _ = Refl
  classCopyStep ne want seen | No reject = void (reject Refl)

private
0 keyCopyPresent : {name : Type} -> (ne : DecEq name) -> (prefixOf : DecodeClass name -> List Nat) ->
  (seen, later : List (DecodeClass name)) -> {key : List Nat} -> Elem key (stableKeysByClass ne prefixOf seen later) ->
  (group : DecodeClass name ** copy : Nat ** (Elem group later, key = prefixOf group ++ [copy], LTE (seenClassCopies ne group seen) copy))
keyCopyPresent ne prefixOf seen [] none = void (uninhabited none)
keyCopyPresent ne prefixOf seen (group :: rest) Here = (group ** seenClassCopies ne group seen ** (Here, Refl, reflexive))
keyCopyPresent ne prefixOf seen (group :: rest) (There later) = case keyCopyPresent ne prefixOf (group :: seen) rest later of
  (found ** copy ** (member, exact, bound)) => (found ** copy ** (There member, exact,
    transitive (classCopyMonotonic ne found group seen) bound))

||| Repeated identical commands are separate IDs because a class counts its
||| own copies. A caller need only prove distinct semantic class prefixes,
||| not any uniqueness or relative ordering of physical birth occurrences.
export
0 stableKeysDistinctByClass : {name : Type} -> (ne : DecEq name) -> (prefixOf : DecodeClass name -> List Nat) ->
  (seen, later : List (DecodeClass name)) ->
  ((a, b : DecodeClass name) -> Elem a later -> Elem b later -> prefixOf a = prefixOf b -> a = b) ->
  UniqueKeys (stableKeysByClass ne prefixOf seen later)
stableKeysDistinctByClass ne prefixOf seen [] injective = UniqueNil
stableKeysDistinctByClass ne prefixOf seen (group :: rest) injective = UniqueCons absent
  (stableKeysDistinctByClass ne prefixOf (group :: seen) rest (\a, b, pa, pb => injective a b (There pa) (There pb)))
  where
    0 absent : Not (Elem (prefixOf group ++ [seenClassCopies ne group seen]) (stableKeysByClass ne prefixOf (group :: seen) rest))
    absent repeated = case keyCopyPresent ne prefixOf (group :: seen) rest repeated of
      (other ** copy ** (inside, same, later)) => case splitLastCopy (prefixOf group) (prefixOf other) (seenClassCopies ne group seen) copy same of
        (sameGroup, sameCopy) => succNotLTEpred (rebase other copy (injective group other Here (There inside) sameGroup) sameCopy later)
      where
        0 rebase : (other : DecodeClass name) -> (copy : Nat) -> group = other -> seenClassCopies ne group seen = copy ->
          LTE (seenClassCopies ne other (group :: seen)) copy -> LT (seenClassCopies ne group seen) (seenClassCopies ne group seen)
        rebase _ copy Refl sameCopy later = replace {p = \low => LTE low (seenClassCopies ne group seen)}
          (classCopyStep ne group seen) (replace {p = LTE (seenClassCopies ne group (group :: seen))} (sym sameCopy) later)

private
0 splitOptionalOnly : (xs, ys : Maybe BirthAddress) -> optionalAddress xs = optionalAddress ys -> xs = ys
splitOptionalOnly xs ys same = fst (splitOptionalAddress xs ys [] []
  (trans (appendNilRightNeutral (optionalAddress xs)) (trans same (sym (appendNilRightNeutral (optionalAddress ys))))))

||| Equality of a scoped semantic class prefix pins the rule family and the
||| input's rooted owner address, never its original raw name or birth site.
export
0 stableScopedClassReadback : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (protocol : RegistrationProtocol key value world error) -> (state : SystemState name key value world error) ->
  (roots : List (RegistrationGeneration name)) -> (births : List (RegistrationEvent name key world error value)) -> (fuel : Nat) ->
  (x, y : name) -> (roleL, roleR : Nat) -> stableClassPrefix ne protocol state roots births fuel (roleL, Just x) =
    stableClassPrefix ne protocol state roots births fuel (roleR, Just y) ->
  (roleL = roleR, slotAddressByOwner ne roots births fuel x = slotAddressByOwner ne roots births fuel y)
stableScopedClassReadback ne protocol state roots births fuel x y roleL roleR same = case splitOptionalAddress
    (slotAddressByOwner ne roots births fuel (slotPriorityOwner ne births roleL x))
    (slotAddressByOwner ne roots births fuel (slotPriorityOwner ne births roleR y))
    (roleL :: optionalAddress (slotAddressByOwner ne roots births fuel x))
    (roleR :: optionalAddress (slotAddressByOwner ne roots births fuel y)) (listTailEqual same) of
  (_, tails) => (listHeadEqual tails, splitOptionalOnly _ _ (listTailEqual tails))

private
0 rootPrefixDifferent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (protocol : RegistrationProtocol key value world error) -> (state : SystemState name key value world error) ->
  (roots : List (RegistrationGeneration name)) -> (births : List (RegistrationEvent name key world error value)) -> (fuel : Nat) ->
  (a, b : Nat) -> (owner : name) -> Not (stableClassPrefix ne protocol state roots births fuel (a, Nothing) =
    stableClassPrefix ne protocol state roots births fuel (b, Just owner))
rootPrefixDifferent ne protocol state roots births fuel a b owner equal = void (uninhabited (listHeadEqual equal))

export
0 stableClassKeysUnique : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (protocol : RegistrationProtocol key value world error) -> (state : SystemState name key value world error) ->
  (roots : List (RegistrationGeneration name)) -> (births : List (RegistrationEvent name key world error value)) -> (fuel : Nat) ->
  (slots : List (DecodeClass name)) -> ((a : Nat) -> Elem (a, Nothing) slots -> a = 0) ->
  ((a, b : Nat) -> (x, y : name) -> Elem (a, Just x) slots -> Elem (b, Just y) slots ->
    slotAddressByOwner ne roots births fuel x = slotAddressByOwner ne roots births fuel y -> x = y) ->
  UniqueKeys (stableKeysByClass ne (stableClassPrefix ne protocol state roots births fuel) [] slots)
stableClassKeysUnique {name} ne protocol state roots births fuel slots noOtherGlobal named =
  stableKeysDistinctByClass ne (stableClassPrefix ne protocol state roots births fuel) [] slots pins
  where
    0 pins : (lhs, rhs : DecodeClass name) -> Elem lhs slots -> Elem rhs slots ->
      stableClassPrefix ne protocol state roots births fuel lhs = stableClassPrefix ne protocol state roots births fuel rhs -> lhs = rhs
    pins (a, Nothing) (b, Nothing) p q equal = cong (, Nothing) (trans (noOtherGlobal a p) (sym (noOtherGlobal b q)))
    pins (a, Nothing) (b, Just owner) p q equal = void (rootPrefixDifferent ne protocol state roots births fuel a b owner equal)
    pins (a, Just owner) (b, Nothing) p q equal = void (rootPrefixDifferent ne protocol state roots births fuel b a owner (sym equal))
    pins (a, Just x) (b, Just y) px py equal = case stableScopedClassReadback ne protocol state roots births fuel x y a b equal of
      (sameRule, sameAddress) => cong2 (,) sameRule (cong Just (named a b x y px py sameAddress))

export
0 stableKeysByClassLength : {name : Type} -> (ne : DecEq name) -> (prefixOf : DecodeClass name -> List Nat) ->
  (seen, later : List (DecodeClass name)) -> length (stableKeysByClass ne prefixOf seen later) = length later
stableKeysByClassLength ne prefixOf seen [] = Refl
stableKeysByClassLength ne prefixOf seen (group :: rest) = cong S (stableKeysByClassLength ne prefixOf (group :: seen) rest)

private
0 liftAddressMemberL : {a : Type} -> {x : a} -> {xs : List a} -> (ys : List a) -> Elem x xs -> Elem x (xs ++ ys)
liftAddressMemberL ys Here = Here
liftAddressMemberL ys (There later) = There (liftAddressMemberL ys later)

private
0 liftAddressMemberR : {a : Type} -> {x : a} -> {ys : List a} -> (xs : List a) -> Elem x ys -> Elem x (xs ++ ys)
liftAddressMemberR [] later = later
liftAddressMemberR (_ :: xs) later = There (liftAddressMemberR xs later)

private
0 unpackAddressMember : {a : Type} -> {x : a} -> (xs : List a) -> {ys : List a} -> Elem x (xs ++ ys) -> Either (Elem x xs) (Elem x ys)
unpackAddressMember [] right = Right right
unpackAddressMember (_ :: _) Here = Left Here
unpackAddressMember (_ :: xs) (There later) = case unpackAddressMember xs later of
  Left inLeft => Left (There inLeft)
  Right inRight => Right inRight

private
0 nameStampExact : {name : Type} -> (ne : DecEq name) -> (roots : List (RegistrationGeneration name)) ->
  ((a, b : RegistrationGeneration name) -> Elem a roots -> Elem b roots -> generationName a = generationName b -> a = b) ->
  (stamp : RegistrationGeneration name) -> Elem stamp roots -> nameStamp ne (generationName stamp) roots = Just stamp
nameStampExact ne [] injective stamp none = void (uninhabited none)
nameStampExact ne (head :: rest) injective stamp inside with (decEq @{ne} (generationName stamp) (generationName head))
  nameStampExact ne (head :: rest) injective stamp inside | Yes exact = cong Just (injective head stamp Here inside (sym exact))
  nameStampExact ne (stamp :: rest) injective stamp Here | No distinct = void (distinct Refl)
  nameStampExact ne (head :: rest) injective stamp (There later) | No _ =
    nameStampExact ne rest (\a, b, pa, pb => injective a b (There pa) (There pb)) stamp later

||| For a scoped original owner the executable class key really uses the
||| authenticated generation rather than the missing-address fallback.
export
0 nativeSlotAddressReadsGeneration : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} -> (trace : Transitions initial final) ->
  {index : RegistrationIndexState name} -> (events : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex trace index events -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (stamp : RegistrationGeneration name) -> RetainedBirthDomain trace events stamp ->
  slotAddressByOwner ne (rootBirthAnchors 0 trace) events (transitionCount trace) (generationName stamp) =
  stableBirthAddress (\s => rootAnchorIndex (generationDictionary @{ne}) s (rootBirthAnchors 0 trace))
    (\s => retainedLink (generationDictionary @{ne}) s events) (transitionCount trace) stamp
nativeSlotAddressReadsGeneration ne trace events scan unique stamp domain =
  rewrite nameStampExact ne (rootBirthAnchors 0 trace ++ birthStamps events)
    (\a, b, pa, pb => nativeDomainRawInjective trace scan unique a b
      (unpackAddressMember (rootBirthAnchors 0 trace) pa) (unpackAddressMember (rootBirthAnchors 0 trace) pb)) stamp (joined domain) in Refl
  where
    0 joined : RetainedBirthDomain trace events stamp -> Elem stamp (rootBirthAnchors 0 trace ++ birthStamps events)
    joined (Left root) = liftAddressMemberL (birthStamps events) root
    joined (Right child) = liftAddressMemberR (rootBirthAnchors 0 trace) child

private
0 namedClassOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slot : GuardSlot name key world error value) -> (tag : Nat) -> (actor : name) ->
  classifySlot slot = (tag, Just actor) -> actionOwner (slotAction slot) = actor
namedClassOwner (MkGuardSlot RootInputSlot rank action) tag actor same = void (nothingIsNotJust (cong snd same))
namedClassOwner (MkGuardSlot (RegistrationSlot _ _) rank action) tag actor same = justInjective (cong snd same)
namedClassOwner (MkGuardSlot GeneratedControlSlot rank (OInsert _ _ _)) tag actor same = justInjective (cong snd same)
namedClassOwner (MkGuardSlot GeneratedControlSlot rank (ORetire _)) tag actor same = justInjective (cong snd same)
namedClassOwner (MkGuardSlot GeneratedControlSlot rank (ORemove _)) tag actor same = justInjective (cong snd same)
namedClassOwner (MkGuardSlot GeneratedControlSlot rank (LBegin _)) tag actor same = justInjective (cong snd same)
namedClassOwner (MkGuardSlot GeneratedControlSlot rank (LAdvance _)) tag actor same = justInjective (cong snd same)
namedClassOwner (MkGuardSlot GeneratedControlSlot rank (LDivert _)) tag actor same = justInjective (cong snd same)
namedClassOwner (MkGuardSlot GeneratedControlSlot rank (LLeave _)) tag actor same = justInjective (cong snd same)
namedClassOwner (MkGuardSlot GeneratedControlSlot rank (LUnload _)) tag actor same = justInjective (cong snd same)
namedClassOwner (MkGuardSlot (ActivationSlot _) rank action) tag actor same = justInjective (cong snd same)

private
0 globalClassRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slot : GuardSlot name key world error value) -> (tag : Nat) -> classifySlot slot = (tag, Nothing) -> tag = 0
globalClassRoot (MkGuardSlot RootInputSlot _ _) tag same = sym (cong fst same)
globalClassRoot (MkGuardSlot (RegistrationSlot _ _) _ _) tag same = void (nothingIsNotJust (sym (cong snd same)))
globalClassRoot (MkGuardSlot GeneratedControlSlot _ (OInsert _ _ _)) tag same = void (nothingIsNotJust (sym (cong snd same)))
globalClassRoot (MkGuardSlot GeneratedControlSlot _ (ORetire _)) tag same = void (nothingIsNotJust (sym (cong snd same)))
globalClassRoot (MkGuardSlot GeneratedControlSlot _ (ORemove _)) tag same = void (nothingIsNotJust (sym (cong snd same)))
globalClassRoot (MkGuardSlot GeneratedControlSlot _ (LBegin _)) tag same = void (nothingIsNotJust (sym (cong snd same)))
globalClassRoot (MkGuardSlot GeneratedControlSlot _ (LAdvance _)) tag same = void (nothingIsNotJust (sym (cong snd same)))
globalClassRoot (MkGuardSlot GeneratedControlSlot _ (LDivert _)) tag same = void (nothingIsNotJust (sym (cong snd same)))
globalClassRoot (MkGuardSlot GeneratedControlSlot _ (LLeave _)) tag same = void (nothingIsNotJust (sym (cong snd same)))
globalClassRoot (MkGuardSlot GeneratedControlSlot _ (LUnload _)) tag same = void (nothingIsNotJust (sym (cong snd same)))
globalClassRoot (MkGuardSlot (ActivationSlot _) _ _) tag same = void (nothingIsNotJust (sym (cong snd same)))

private
0 classSourceSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slots : List (GuardSlot name key world error value)) -> (group : DecodeClass name) -> Elem group (map classifySlot slots) ->
  (slot : GuardSlot name key world error value ** (Elem slot slots, classifySlot slot = group))
classSourceSlot [] group none = void (uninhabited none)
classSourceSlot (head :: _) _ Here = (head ** (Here, Refl))
classSourceSlot (_ :: rest) group (There later) = case classSourceSlot rest group later of
  (slot ** (inside, same)) => (slot ** (There inside, same))

private
0 slotAddressByMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  (slots : List (GuardSlot name key world error value)) -> (slot : GuardSlot name key world error value) -> Elem slot slots ->
  (i : Nat ** (Elem i (numberSlots 0 (length slots)), slotAt slots i = Just slot))
slotAddressByMember [] slot none = void (uninhabited none)
slotAddressByMember (slot :: rest) slot Here = (Z ** (Here, Refl))
slotAddressByMember (_ :: rest) slot (There later) = case slotAddressByMember rest slot later of
  (i ** (member, read)) => (S i ** (There (raise 0 (length rest) i member), read))
  where
    0 raise : (start, count, i : Nat) -> Elem i (numberSlots start count) -> Elem (S i) (numberSlots (S start) count)
    raise start Z i none = void (uninhabited none)
    raise start (S n) start Here = Here
    raise start (S n) i (There rest) = There (raise (S start) n i rest)

private
0 residentUseOrBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) -> Either (parent : Parent name ** component : Component key value world error **
    action = OInsert (actionOwner action) parent component) (RequiresResident (actionOwner action) action)
residentUseOrBirth (OInsert n p c) = Left (p ** c ** Refl)
residentUseOrBirth (ORetire _) = Right NeedsRetireTarget
residentUseOrBirth (ORemove _) = Right NeedsRemoveTarget
residentUseOrBirth (LBegin _) = Right NeedsBeginTarget
residentUseOrBirth (LAdvance _) = Right NeedsAdvanceTarget
residentUseOrBirth (LDivert _) = Right NeedsDivertTarget
residentUseOrBirth (LLeave _) = Right NeedsLeaveTarget
residentUseOrBirth (LUnload _) = Right NeedsUnloadTarget

private
0 nativeDomainByReducedOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, final : SystemState name key value world error} -> (original : Transitions initial final) ->
  {index : RegistrationIndexState name} -> (events : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex original index events ->
  CanonicalizationPremises name key world error value protocol ne ke original ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (action : Action name key value world error) -> LocatedActionOccurrence action (reducedTrace reduction) ->
  (stamp : RegistrationGeneration name ** (generationName stamp = actionOwner action, RetainedBirthDomain original events stamp))
nativeDomainByReducedOccurrence {name} {key} {world} {error} {value} ne ke protocol original events scan premises reduction action hit =
  case residentUseOrBirth action of
    Left (parent ** component ** same) => seal parent component
      (replace {p = \a => LocatedActionOccurrence a (reducedTrace reduction)} same hit)
    Right needs => case birthAtScopeUse ne ke (replayAligned (chainReplayCapital (reducedPremises reduction)))
      (replayInitialEmpty (chainReplayCapital (reducedPremises reduction))) (actionOwner action) hit needs of
      (parent ** component ** birth) => seal parent component birth
  where
    0 seal : (parent : Parent name) -> (component : Component key value world error) ->
      (birth : LocatedActionOccurrence (OInsert (actionOwner action) parent component) (reducedTrace reduction)) ->
      (stamp : RegistrationGeneration name ** (generationName stamp = actionOwner action, RetainedBirthDomain original events stamp))
    seal parent component birth = (MkRegistrationGeneration (actionOwner action)
      (locatedActionOrdinal (replayActionOrigin (reductionOccurrenceCorrespondence reduction) birth)) **
      (Refl, reducedBirthInAddressDomain ne ke protocol original scan premises reduction parent birth))

||| Complete decoding of the actual reduced word authenticates *all* slot
||| owners. The semantic ranks are therefore injective on its physical IDs;
||| no leftover physical tie-break can decide this native search.
export
0 decodedStableKeysDistinct : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, final : SystemState name key value world error} -> (original : Transitions initial final) ->
  {index : RegistrationIndexState name} -> (events : List (RegistrationEvent name key world error value)) ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex original index events ->
  CanonicalizationPremises name key world error value protocol ne ke original ->
  UniqueRawNameInsertions name key world error value ne ke original ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (first : GuardSlot name key world error value) -> (rest : List (GuardSlot name key world error value)) ->
  (ids : List Nat) -> Reorders (numberSlots 0 (length (first :: rest))) ids ->
  CanonicalWord ne ke (map (slotLabel first rest) ids) (reducedTrace reduction) ->
  UniqueKeys (stableSlotKeys ne protocol final (rootBirthAnchors 0 original) events (transitionCount original) (first :: rest))
decodedStableKeysDistinct {name} {key} {world} {error} {value} ne ke protocol {final} original events scan premises unique reduction first rest ids perm word =
  stableClassKeysUnique ne protocol final (rootBirthAnchors 0 original) events (transitionCount original) (map classifySlot (first :: rest)) global injective
  where
    0 global : (tag : Nat) -> Elem (tag, Nothing) (map classifySlot (first :: rest)) -> tag = 0
    global tag appearance = case classSourceSlot (first :: rest) (tag, Nothing) appearance of
      (slot ** (_, exact)) => globalClassRoot slot tag exact

    0 domainOf : (tag : Nat) -> (actor : name) -> Elem (tag, Just actor) (map classifySlot (first :: rest)) ->
      (stamp : RegistrationGeneration name ** (generationName stamp = actor, RetainedBirthDomain original events stamp))
    domainOf tag actor belongs = case classSourceSlot (first :: rest) (tag, Just actor) belongs of
      (slot ** (inside, tagged)) => case slotAddressByMember (first :: rest) slot inside of
        (i ** (numbered, atI)) => case locateDecodedID (slotLabel first rest) ids word i (fst (reordersSameVertices perm i) numbered) of
          (located ** _) => case nativeDomainByReducedOccurrence ne ke protocol original events scan premises reduction (slotAction slot)
            (replace {p = \a => LocatedActionOccurrence a (reducedTrace reduction)} (slotLabelPresent first rest i slot atI) located) of
            (stamp ** (owner, domain)) => (stamp ** (trans owner (namedClassOwner slot tag actor tagged), domain))

    0 injective : (a, b : Nat) -> (x, y : name) -> Elem (a, Just x) (map classifySlot (first :: rest)) ->
      Elem (b, Just y) (map classifySlot (first :: rest)) -> slotAddressByOwner ne (rootBirthAnchors 0 original) events (transitionCount original) x =
        slotAddressByOwner ne (rootBirthAnchors 0 original) events (transitionCount original) y -> x = y
    injective a b x y px py same = case domainOf a x px of
      (stampX ** (rawX, domainX)) => case domainOf b y py of
        (stampY ** (rawY, domainY)) => trans (sym rawX) (trans (cong generationName
          (nativeAddressInjection ne ke protocol original events scan premises unique reduction (generationDictionary @{ne}) stampX stampY domainX domainY
            (trans (sym (nativeSlotAddressReadsGeneration ne original events scan unique stampX domainX))
              (trans (cong (slotAddressByOwner ne (rootBirthAnchors 0 original) events (transitionCount original)) rawX)
                (trans same (trans (cong (slotAddressByOwner ne (rootBirthAnchors 0 original) events (transitionCount original)) (sym rawY))
                  (nativeSlotAddressReadsGeneration ne original events scan unique stampY domainY))))))) rawY)

export
0 stableSlotKeysLength : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (protocol : RegistrationProtocol key value world error) -> (state : SystemState name key value world error) ->
  (roots : List (RegistrationGeneration name)) -> (births : List (RegistrationEvent name key world error value)) -> (fuel : Nat) ->
  (slots : List (GuardSlot name key world error value)) -> length (stableSlotKeys ne protocol state roots births fuel slots) = length slots
stableSlotKeysLength {name} {key} {world} {error} {value} ne protocol state roots births fuel slots =
  trans (stableKeysByClassLength ne (stableClassPrefix ne protocol state roots births fuel) [] (map classifySlot slots)) (classLength slots)
  where
    0 classLength : (rows : List (GuardSlot name key world error value)) -> length (map classifySlot rows) = length rows
    classLength [] = Refl
    classLength (_ :: rest) = cong S (classLength rest)
