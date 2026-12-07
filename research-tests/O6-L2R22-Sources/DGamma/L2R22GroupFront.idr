module DGamma.L2R22GroupFront

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import DGamma.L2R21Group
import DGamma.L2R22GroupMeasure
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The old front classifier and the native phase owner inspect the same
||| actual source. A matched child owner excludes root Retire AND Remove.
export
0 ownedControlsAreNotRoots : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (source : SystemState name key value world error) -> (child, owner : name) ->
  (0 owned : phaseActionOwner nameEq source (ORetire child) = Just owner) ->
  (DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORetire child) source = False,
   DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORemove child) source = False)
ownedControlsAreNotRoots {name} {key} {world} {error} {value} nameEq source child owner owned =
  fromLookup (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry source)) Refl owned
  where
    0 fromLookup : (found : Maybe (Fiber name key value world error)) ->
      (0 lookupExact : lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry source) = found) ->
      (0 observedOwner : phaseControlOwner nameEq child source found lookupExact = Just owner) ->
      (DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORetire child) source = False,
       DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORemove child) source = False)
    fromLookup Nothing lookupExact observedOwner = absurd observedOwner
    fromLookup (Just fiber) lookupExact observedOwner =
      fromParent (fiberParent fiber) Refl observedOwner
      where
        0 fromParent : (parent : Parent name) -> (0 stateParent : fiberParent fiber = parent) ->
          (0 selected : phaseParentOwner parent = Just owner) ->
          (DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORetire child) source = False,
           DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq (ORemove child) source = False)
        fromParent Root stateParent selected = absurd selected
        fromParent (ChildOf host) stateParent _ = rewrite lookupExact in rewrite stateParent in (Refl, Refl)

||| Translate an ACTUAL owner observation to absence of a root at this edge.
export
0 ownerExcludesRootInput : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (source : SystemState name key value world error) ->
  (action : Action name key value world error) -> (owner : name) ->
  (0 actual : phaseActionOwner nameEq source action = Just owner) ->
  DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq action source = False
ownerExcludesRootInput nameEq source (OInsert actor Root comp) owner actual = absurd actual
ownerExcludesRootInput nameEq source (OInsert actor (ChildOf host) comp) owner actual = Refl
ownerExcludesRootInput nameEq source (ORetire child) owner actual = fst (ownedControlsAreNotRoots nameEq source child owner actual)
ownerExcludesRootInput nameEq source (ORemove child) owner actual = snd (ownedControlsAreNotRoots nameEq source child owner actual)
ownerExcludesRootInput nameEq source (LBegin actor) owner actual = Refl
ownerExcludesRootInput nameEq source (LAdvance actor) owner actual = Refl
ownerExcludesRootInput nameEq source (LDivert actor) owner actual = Refl
ownerExcludesRootInput nameEq source (LUnload actor) owner actual = Refl
ownerExcludesRootInput nameEq source (LLeave actor) owner actual = Refl

||| On a proven internal native edge both old acceptance checks see only the
||| tail; the actual lifecycle bit is still threaded into that tail.
export
0 frontSilentNativeStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, source, middle, last : SystemState name key value world error} ->
  {global : Transitions initial final} -> {rest : Transitions middle last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (ordinal : Nat) -> (seen : Bool) -> (edge : Transition source middle) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest) ->
  (0 internal : DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value nameEq
    (transitionAction edge) source = False) ->
  scanFrontDisposition nameEq keyEq whole ordinal seen
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source edge rest tail) =
  scanFrontDisposition nameEq keyEq whole (S ordinal) (seen || isLifecycleAction (transitionAction edge)) tail
frontSilentNativeStep {source} nameEq keyEq whole ordinal seen (Fired ne ke action tag checked) tail internal =
  rewrite internal in headSilent seen (rootControlAction action) (scanFrontDisposition nameEq keyEq whole (S ordinal) (seen || isLifecycleAction action) tail)
  where
    0 headSilent : (seenLife, isControl : Bool) -> (result : (Bool, Bool)) ->
      frontControlHead (not (seenLife && False && not (originForced nameEq keyEq whole (rootOriginAt nameEq (actionOwner action) ordinal (scanRootCatalog 0 whole)))))
        (not (isControl && False && originForced nameEq keyEq whole (rootOriginAt nameEq (actionOwner action) ordinal (scanRootCatalog 0 whole)))) result = result
    headSilent False False (a, b) = Refl
    headSilent False True (a, b) = Refl
    headSilent True False (a, b) = Refl
    headSilent True True (a, b) = Refl

||| Owned core heads do not constrain the later accepted region. We retain
||| their physical offset and actual lifecycle-seen bit, not an empty prefix.
export
0 frontAcrossOwnedPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, source, mid, last : SystemState name key value world error} ->
  {global : Transitions initial final} -> {pre : Transitions source mid} -> {post : Transitions mid last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (ordinal : Nat) -> (seen : Bool) ->
  (prior : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (suffix : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value post) ->
  (0 owned : All (\event => fst event = Just owner) (phaseEvents nameEq prior)) ->
  (0 tailOK : (flag : Bool) -> scanFrontDisposition nameEq keyEq whole (transitionCount pre + ordinal) flag suffix = (True, True)) ->
  scanFrontDisposition nameEq keyEq whole ordinal seen (appendAvailability prior suffix) = (True, True)
frontAcrossOwnedPrefix nameEq keyEq owner whole ordinal seen (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) suffix [] tailOK = tailOK seen
frontAcrossOwnedPrefix {post} nameEq keyEq owner whole ordinal seen
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest tail) suffix (found :: restOwned) tailOK =
  trans (frontSilentNativeStep nameEq keyEq whole ordinal seen (Fired ne ke action tag checked)
    (appendAvailability tail suffix) (ownerExcludesRootInput nameEq source action owner found))
    (frontAcrossOwnedPrefix nameEq keyEq owner whole (S ordinal) (seen || isLifecycleAction action) tail suffix restOwned
      (\flag => replace {p = \at => scanFrontDisposition nameEq keyEq whole at flag suffix = (True, True)}
        (plusSuccRightSucc (transitionCount rest) ordinal) (tailOK flag)))

||| Origin reconstruction uses the physical latest matching birth. It does
||| not compare dictionaries or assume that a same-name earlier entry is absent.
export
0 originsAtBothBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (first, second : RootCatalogEntry name key world error value) ->
  (0 order : LT (catalogOrdinal first) (catalogOrdinal second)) ->
  (rootOriginAt nameEq (catalogRoot first) (catalogOrdinal first) [first, second] = Just (catalogOrdinal first),
   rootOriginAt nameEq (catalogRoot second) (catalogOrdinal second) [first, second] = Just (catalogOrdinal second))
originsAtBothBirths {name} {key} {world} {error} {value} nameEq first second order =
  case groupNatComparisons (catalogOrdinal first) (catalogOrdinal second) order of
    (firstLe, secondLe, before, notAfter, _, _, _, _, _, _, _, _) =>
      (cong observedLatest (filterObservedTwo
        (\entry => catalogOrdinal entry <= catalogOrdinal first && isYes (decEq @{nameEq} (catalogRoot first) (catalogRoot entry)))
        first second True False (onLe firstLe (sameName (catalogRoot first))) (offLe notAfter)),
       laterOrigin (isYes (decEq @{nameEq} (catalogRoot second) (catalogRoot first))) Refl before secondLe)
  where
    0 observedLatest : List (RootCatalogEntry name key world error value) -> Maybe Nat
    observedLatest xs = map pred (lastReleaseCut (map catalogOrdinal xs))
    0 self : (n : name) -> (answer : Dec (n = n)) -> isYes answer = True
    self n (Yes ok) = Refl
    self n (No bad) = absurd (bad Refl)
    0 sameName : (n : name) -> isYes (decEq @{nameEq} n n) = True
    sameName n = self n (decEq @{nameEq} n n)
    0 offLe : {before, yesName : Bool} -> (0 early : before = False) -> (before && yesName) = False
    offLe Refl = Refl
    0 onLe : {before, yesName, seen : Bool} -> (0 early : before = True) -> (0 match : yesName = seen) -> (before && yesName) = seen
    onLe Refl Refl = Refl
    0 strictCompare : (x, y : Nat) -> (0 strict : LT x y) -> compareNat x y = LT
    strictCompare Z (S y) _ = Refl
    strictCompare (S x) (S y) (LTESucc strict) = strictCompare x y strict
    strictCompare x Z strict = absurd strict
    0 laterOrigin : (seen : Bool) -> (0 earlierName : isYes (decEq @{nameEq} (catalogRoot second) (catalogRoot first)) = seen) ->
      (0 before : (catalogOrdinal first <= catalogOrdinal second) = True) ->
      (0 secondLe : (catalogOrdinal second <= catalogOrdinal second) = True) ->
      rootOriginAt nameEq (catalogRoot second) (catalogOrdinal second) [first, second] = Just (catalogOrdinal second)
    laterOrigin False earlierName before secondLe = cong observedLatest
      (filterObservedTwo (\entry => catalogOrdinal entry <= catalogOrdinal second && isYes (decEq @{nameEq} (catalogRoot second) (catalogRoot entry)))
        first second False True (onLe before earlierName) (onLe secondLe (sameName (catalogRoot second))))
    laterOrigin True earlierName before secondLe = trans (cong observedLatest
      (filterObservedTwo (\entry => catalogOrdinal entry <= catalogOrdinal second && isYes (decEq @{nameEq} (catalogRoot second) (catalogRoot entry)))
        first second True True (onLe before earlierName) (onLe secondLe (sameName (catalogRoot second)))))
      (rewrite strictCompare (catalogOrdinal first) (catalogOrdinal second) order in Refl)

||| Connect the two native order/rank observations to the OLD origin-based
||| front predicate, which is not the inductive ForceOnTrace definition.
export
0 bothGroupOriginsForced : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {global : Transitions initial final} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (first, second : RootCatalogEntry name key world error value) -> (cut : Nat) ->
  (0 actual : GroupForcing name key world error value nameEq keyEq whole first second cut) ->
  (originForced nameEq keyEq whole (rootOriginAt nameEq (catalogRoot first) (catalogOrdinal first) (scanRootCatalog 0 whole)) = True,
   originForced nameEq keyEq whole (rootOriginAt nameEq (catalogRoot second) (catalogOrdinal second) (scanRootCatalog 0 whole)) = True)
bothGroupOriginsForced nameEq keyEq whole first second cut (MkGroupForcing catalog order firstAnchor secondAnchor _ _) =
  case originsAtBothBirths nameEq first second order of
    (firstOrigin, secondOrigin) =>
      (trans (cong (originForced nameEq keyEq whole)
        (trans (cong (rootOriginAt nameEq (catalogRoot first) (catalogOrdinal first)) catalog) firstOrigin))
        (rewrite firstAnchor in Refl),
       trans (cong (originForced nameEq keyEq whole)
        (trans (cong (rootOriginAt nameEq (catalogRoot second) (catalogOrdinal second)) catalog) secondOrigin))
        (rewrite secondAnchor in Refl))

||| A root birth whose native latest origin is forced is accepted even if
||| the core already saw lifecycle. An insertion is not a root control.
export
0 frontForcedBirthStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, source, mid, last : SystemState name key value world error} ->
  {global : Transitions initial final} -> {rest : Transitions mid last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (ordinal : Nat) -> (seen : Bool) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root comp) source = Just (OInsertTag, mid)) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest) ->
  (0 forcedOrigin : originForced nameEq keyEq whole (rootOriginAt nameEq root ordinal (scanRootCatalog 0 whole)) = True) ->
  scanFrontDisposition nameEq keyEq whole ordinal seen
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired nameEq keyEq (OInsert root Root comp) OInsertTag checked) rest tail) =
  scanFrontDisposition nameEq keyEq whole (S ordinal) seen tail
frontForcedBirthStep nameEq keyEq root comp whole ordinal False checked tail forcedOrigin =
  neutral (scanFrontDisposition nameEq keyEq whole (S ordinal) False tail)
  where
    0 neutral : (result : (Bool, Bool)) -> frontControlHead True True result = result
    neutral (a, b) = Refl
frontForcedBirthStep nameEq keyEq root comp whole ordinal True checked tail forcedOrigin =
  rewrite forcedOrigin in neutral (scanFrontDisposition nameEq keyEq whole (S ordinal) True tail)
  where
    0 neutral : (result : (Bool, Bool)) -> frontControlHead True True result = result
    neutral (a, b) = Refl

||| A complete owned suffix is front/control quiet for any global catalog and
||| incoming lifecycle bit; this is genuinely about native source owners.
export
0 frontOwnedTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, source, last : SystemState name key value world error} ->
  {global : Transitions initial final} -> {rest : Transitions source last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (ordinal : Nat) -> (seen : Bool) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest) ->
  (0 each : All (\event => fst event = Just owner) (phaseEvents nameEq tail)) ->
  scanFrontDisposition nameEq keyEq whole ordinal seen tail = (True, True)
frontOwnedTail nameEq keyEq owner whole ordinal seen (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) [] = Refl
frontOwnedTail nameEq keyEq owner whole ordinal seen
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest tail) (owned :: more) =
  trans (frontSilentNativeStep nameEq keyEq whole ordinal seen (Fired ne ke action tag checked) tail
    (ownerExcludesRootInput nameEq source action owner owned))
    (frontOwnedTail nameEq keyEq owner whole (S ordinal) (seen || isLifecycleAction action) tail more)

||| Discharge BOTH old scanner invariants at the actual normalized group.
||| No target invariant is supplied. Prefix and suffix are classified at
||| their original native sources, and the two births retain their origins.
export
0 nativeTerminalFrontBits : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {m : Nat} ->
  {initial, boundary, afterFirst, afterSecond, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {post : Transitions afterSecond last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) afterFirst = Just (OInsertTag, afterSecond)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  scanFrontDisposition nameEq keyEq
    (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireEmpty afterFirst) nextCheck after) 0 False
    (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireEmpty afterFirst) nextCheck after) = (True, True)
nativeTerminalFrontBits {name} {key} {world} {error} {value} {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp}
  {boundary} {afterFirst} {afterSecond} {pre} {post} base ready skipNext firstCheck nextCheck after =
  frontAcrossOwnedPrefix nameEq keyEq owner whole 0 False base births (releasePrefixOwned ready) finish
  where
    0 firstEdge : Transition boundary afterFirst
    firstEdge = Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck
    0 secondEdge : Transition afterFirst afterSecond
    secondEdge = Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck
    0 lastBirth : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (MoreTransitions secondEdge post)
    lastBirth = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep afterFirst secondEdge post (retireSpineTrail after)
    0 births : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (MoreTransitions firstEdge (MoreTransitions secondEdge post))
    births = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary firstEdge (MoreTransitions secondEdge post) lastBirth
    0 whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions pre (MoreTransitions firstEdge (MoreTransitions secondEdge post)))
    whole = groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireEmpty afterFirst) nextCheck after
    0 x : Nat
    x = transitionCount pre + 0
    0 witnessed : (originForced nameEq keyEq whole (rootOriginAt nameEq seed x (scanRootCatalog 0 whole)) = True,
      originForced nameEq keyEq whole (rootOriginAt nameEq later (S x) (scanRootCatalog 0 whole)) = True)
    witnessed = bothGroupOriginsForced nameEq keyEq whole (MkRootCatalogEntry x seed firstComp)
      (MkRootCatalogEntry (S x) later nextComp) (S (soleReleaseSlot ready))
      (groupForcingFromRelease base ready skipNext firstCheck (RetireEmpty afterFirst) nextCheck after)
    0 finish : (seen : Bool) -> scanFrontDisposition nameEq keyEq whole x seen births = (True, True)
    finish seen = trans (frontForcedBirthStep nameEq keyEq seed firstComp whole x seen firstCheck lastBirth (fst witnessed))
      (trans (frontForcedBirthStep nameEq keyEq later nextComp whole (S x) seen nextCheck (retireSpineTrail after) (snd witnessed))
        (frontOwnedTail nameEq keyEq owner whole (S (S x)) seen (retireSpineTrail after) (retireSpineOwned after)))
