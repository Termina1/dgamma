module DGamma.L2R21Group

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R17PhaseInterval
import DGamma.L2R19PrefixPhases
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireProgress
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireNormalize
import DGamma.L2R21Episode
import Data.Bool
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Prefix at the completed release, first checked root, checked foreign
||| Retires, second checked root, more checked foreign Retires. The first
||| root never crosses the second. Both root components may declare keys.
public export
0 groupSchedule : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, afterFirst, beforeSecond, afterSecond, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst beforeSecond} -> {post : Transitions afterSecond last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (before : RetireSpine nameEq keyEq later owner n past) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) beforeSecond = Just (OInsertTag, afterSecond)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions past (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post))))
groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} {boundary} {past} {post}
  base firstCheck before nextCheck after = appendAvailability base
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary
      (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions past (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post))
      (retireRootSchedule {nameEq} {keyEq} {root = later} {owner} {component = nextComp}
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd _) before nextCheck after))

||| Scan a literal suffix of two retire runs around one root. It always has
||| one birth and no ORemove, even for an unrelated component's release scan.
export
0 retireTailScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {n, m : Nat} ->
  {first, beforeRoot, afterRoot, last : SystemState name key value world error} ->
  {past : Transitions first beforeRoot} -> {post : Transitions afterRoot last} ->
  (observing : Component key value world error) -> (offset, bound : Nat) ->
  (before : RetireSpine nameEq keyEq root owner n past) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) beforeRoot = Just (OInsertTag, afterRoot)) ->
  (after : RetireSpine nameEq keyEq root owner m post) ->
  (scanRootCatalog offset (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component}
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first) before checked after) =
      [MkRootCatalogEntry (transitionCount past + offset) root component],
   scanReleaseOrdinals nameEq keyEq observing offset bound (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component}
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first) before checked after) = [])
retireTailScans {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {owner} {component} {beforeRoot} {past} {post}
  observing offset bound before checked after =
  (trans (fst scanned) (rewrite fst (snd pastFacts) in rewrite fst (snd postFacts) in Refl),
   trans (snd scanned) (rewrite snd (snd pastFacts) in
     rewrite andFalseFalse ((transitionCount past + offset) < bound) in snd (snd postFacts)))
  where
    0 edge : Transition beforeRoot afterRoot
    edge = Fired nameEq keyEq (OInsert root Root component) OInsertTag checked
    0 suffix : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (MoreTransitions edge post)
    suffix = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep beforeRoot edge post (retireSpineTrail after)
    0 scanned : (scanRootCatalog offset (appendAvailability (retireSpineTrail before) suffix) =
      scanRootCatalog offset (retireSpineTrail before) ++ scanRootCatalog (transitionCount past + offset) suffix,
      scanReleaseOrdinals nameEq keyEq observing offset bound (appendAvailability (retireSpineTrail before) suffix) =
      scanReleaseOrdinals nameEq keyEq observing offset bound (retireSpineTrail before) ++
        scanReleaseOrdinals nameEq keyEq observing (transitionCount past + offset) bound suffix)
    scanned = retireNativeScanAppend nameEq keyEq observing offset bound (retireSpineTrail before) suffix
    0 pastFacts : (transitionCount past = n, scanRootCatalog offset (retireSpineTrail before) = [],
      scanReleaseOrdinals nameEq keyEq observing offset bound (retireSpineTrail before) = [])
    pastFacts = retireSpineScans nameEq keyEq observing offset bound before
    0 postFacts : (transitionCount post = m, scanRootCatalog (S (transitionCount past + offset)) (retireSpineTrail after) = [],
      scanReleaseOrdinals nameEq keyEq observing (S (transitionCount past + offset)) bound (retireSpineTrail after) = [])
    postFacts = retireSpineScans nameEq keyEq observing (S (transitionCount past + offset)) bound after

||| The complete catalog keeps both native ranks; every component's release
||| scan is exactly its original prefix scan, at any desired bound.
export
0 groupScheduleScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, afterFirst, beforeSecond, afterSecond, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst beforeSecond} -> {post : Transitions afterSecond last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (before : RetireSpine nameEq keyEq later owner n past) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) beforeSecond = Just (OInsertTag, afterSecond)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  (observing : Component key value world error) -> (bound : Nat) ->
  (scanRootCatalog 0 (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck before nextCheck after) =
     scanRootCatalog 0 base ++ [MkRootCatalogEntry (transitionCount pre + 0) seed firstComp,
       MkRootCatalogEntry (transitionCount past + S (transitionCount pre + 0)) later nextComp],
   scanReleaseOrdinals nameEq keyEq observing 0 bound
      (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck before nextCheck after) =
     scanReleaseOrdinals nameEq keyEq observing 0 bound base)
groupScheduleScans {name} {key} {world} {error} {value} {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp}
  {boundary} {afterFirst} {pre} {past} {post} base firstCheck before nextCheck after observing bound =
  (trans (fst scanned) (rewrite fst tailFacts in Refl),
   trans (snd scanned) (rewrite andFalseFalse ((transitionCount pre + 0) < bound) in
     rewrite snd tailFacts in appendNilRightNeutral (scanReleaseOrdinals nameEq keyEq observing 0 bound base)))
  where
    0 secondPart : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions past (MoreTransitions (Fired {before = beforeSecond} {afterState = afterSecond} nameEq keyEq
        (OInsert later Root nextComp) OInsertTag nextCheck) post))
    secondPart = retireRootSchedule {nameEq} {keyEq} {root = later} {owner} {component = nextComp}
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd afterFirst) before nextCheck after
    0 firstTail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (MoreTransitions (Fired {before = boundary} {afterState = afterFirst} nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
        (appendTransitions past (MoreTransitions (Fired {before = beforeSecond} {afterState = afterSecond} nameEq keyEq
          (OInsert later Root nextComp) OInsertTag nextCheck) post)))
    firstTail = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary
      (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck) _ secondPart
    0 scanned : (scanRootCatalog 0 (appendAvailability base firstTail) =
      scanRootCatalog 0 base ++ scanRootCatalog (transitionCount pre + 0) firstTail,
      scanReleaseOrdinals nameEq keyEq observing 0 bound (appendAvailability base firstTail) =
      scanReleaseOrdinals nameEq keyEq observing 0 bound base ++
        scanReleaseOrdinals nameEq keyEq observing (transitionCount pre + 0) bound firstTail)
    scanned = retireNativeScanAppend nameEq keyEq observing 0 bound base firstTail
    0 tailFacts : (scanRootCatalog (S (transitionCount pre + 0)) secondPart =
      [MkRootCatalogEntry (transitionCount past + S (transitionCount pre + 0)) later nextComp],
      scanReleaseOrdinals nameEq keyEq observing (S (transitionCount pre + 0)) bound secondPart = [])
    tailFacts = retireTailScans observing (S (transitionCount pre + 0)) bound before nextCheck after

||| Translate strict physical order to the comparisons used by the catalog.
export
0 groupNatComparisons : (x, y : Nat) -> (0 ordered : LT x y) ->
  ((x <= x) = True, (y <= y) = True, (x <= y) = True, (y <= x) = False,
    (x < y) = True, (y < x) = False, (x < x) = False, (y < y) = False,
    (x == x) = True, (y == x) = False, (x == y) = False, (y == y) = True)
groupNatComparisons Z (S right) ordered =
  (Refl, selfLe (S right), Refl, Refl, Refl, Refl, Refl, selfNotLt (S right), Refl, Refl, Refl, selfEq (S right))
  where
    0 selfLe : (k : Nat) -> (k <= k) = True
    selfLe k = rewrite compareNatDiag k in Refl
    0 selfNotLt : (k : Nat) -> (k < k) = False
    selfNotLt k = rewrite compareNatDiag k in Refl
    0 selfEq : (k : Nat) -> (k == k) = True
    selfEq Z = Refl
    selfEq (S k) = selfEq k
groupNatComparisons (S left) (S right) (LTESucc earlier) = groupNatComparisons left right earlier
groupNatComparisons x Z ordered = absurd ordered

||| With one release for the first birth and no own release for the second,
||| the second inherits precisely the first cut, not a second key seed.
export
0 twoBirthAnchorEquations : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, last : SystemState name key value world error} -> {trace : Transitions initial last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (seed, later : name) -> (firstComp, nextComp : Component key value world error) -> (x, y, slot : Nat) ->
  (0 order : LT x y) ->
  (0 catalog : scanRootCatalog 0 trail = [MkRootCatalogEntry x seed firstComp, MkRootCatalogEntry y later nextComp]) ->
  (0 fromFirst : scanReleaseOrdinals nameEq keyEq firstComp 0 x trail = [slot]) ->
  (0 fromNext : scanReleaseOrdinals nameEq keyEq nextComp 0 y trail = []) ->
  (anchorOf nameEq keyEq trail x = Just (S slot), anchorOf nameEq keyEq trail y = Just (S slot),
    keyForcedOrdinal nameEq keyEq trail x = True, keyForcedOrdinal nameEq keyEq trail y = False)
twoBirthAnchorEquations nameEq keyEq trail seed later firstComp nextComp x y slot order catalog fromFirst fromNext =
  case groupNatComparisons x y order of
    (xx, yy, xy, yx, lx, ly, lxx, lyy, exx, eyx, exy, eyy) =>
      (rewrite catalog in rewrite xx in rewrite yx in rewrite fromFirst in Refl,
       rewrite catalog in rewrite xy in rewrite yy in rewrite fromFirst in rewrite fromNext in Refl,
       rewrite catalog in rewrite exx in rewrite fromFirst in Refl,
       rewrite catalog in rewrite exy in rewrite eyy in rewrite fromNext in Refl)

||| The complete same-cut group retains both physical births, in order.
export
0 twoBirthPlacedCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, last : SystemState name key value world error} -> {trace : Transitions initial last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (left, right : RootCatalogEntry name key world error value) -> (cut : Nat) ->
  (0 catalog : scanRootCatalog 0 trail = [left, right]) ->
  (0 leftAnchor : anchorOf nameEq keyEq trail (catalogOrdinal left) = Just cut) ->
  (0 rightAnchor : anchorOf nameEq keyEq trail (catalogOrdinal right) = Just cut) ->
  [left, right] = placedRootsAt nameEq keyEq trail cut
twoBirthPlacedCatalog nameEq keyEq trail left right cut catalog leftAnchor rightAnchor =
  sym (trans (cong (filter (\entry => anchorOf nameEq keyEq trail (catalogOrdinal entry) == Just cut)) catalog)
    (retain (\entry => anchorOf nameEq keyEq trail (catalogOrdinal entry) == Just cut) left right
      (rewrite leftAnchor in sameCut cut) (rewrite rightAnchor in sameCut cut)))
  where
    0 sameCut : (n : Nat) -> (n == n) = True
    sameCut Z = Refl
    sameCut (S n) = sameCut n
    0 retain : {a : Type} -> (test : a -> Bool) -> (l, r : a) ->
      (0 lhs : test l = True) -> (0 rhs : test r = True) -> filter test [l,r] = [l,r]
    retain test l r lhs rhs = rewrite lhs in rewrite rhs in Refl

||| A complete phase family for both native births, obtained by attaching
||| the checked continuation to one actual source-local release interval.
||| The second phase uses the first birth as seed, not a fictional release.
export
0 phasesFromTwoBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, boundary, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {trace : Transitions initial last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (suffix : Transitions boundary last) -> (0 split : appendTransitions pre suffix = trace) ->
  (seed, later : RootCatalogEntry name key world error value) -> (slot : Nat) ->
  (0 actualCatalog : scanRootCatalog 0 trail = [seed, later]) ->
  (0 order : LT (catalogOrdinal seed) (catalogOrdinal later)) ->
  (0 seedForced : keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed) = True) ->
  (0 firstAnchor : anchorOf nameEq keyEq trail (catalogOrdinal seed) = Just (S slot)) ->
  (0 nextAnchor : anchorOf nameEq keyEq trail (catalogOrdinal later) = Just (S slot)) ->
  (0 releaseBeforeSeed : LTE (S slot) (catalogOrdinal seed)) ->
  NativePhaseInterval name key world error value nameEq actor (catalogComponent seed) pre slot ->
  RetireSchedulePhaseFamily nameEq keyEq trail
phasesFromTwoBirths {name} {key} {world} {error} {value}
  nameEq keyEq actor trail suffix split seed later slot actualCatalog order seedForced firstAnchor nextAnchor beforeSeed interval item seen _ =
  oneOfTwo item (replace {p = Elem item} actualCatalog seen)
  where
    0 oneOfTwo : (candidate : RootCatalogEntry name key world error value) ->
      (0 found : Elem candidate [seed, later]) -> ForcedRootPhase name key world error value nameEq keyEq trail candidate
    oneOfTwo _ Here = phaseFromPreservedPrefixInterval nameEq keyEq trail suffix split seed seed slot actor
      (replace {p = Elem seed} (sym actualCatalog) Here) reflexive seedForced firstAnchor beforeSeed interval
    oneOfTwo _ (There Here) = phaseFromPreservedPrefixInterval nameEq keyEq trail suffix split later seed slot actor
      (replace {p = Elem seed} (sym actualCatalog) Here) (lteSuccLeft order) seedForced nextAnchor
      (transitive beforeSeed (lteSuccLeft order)) interval
    oneOfTwo _ (There (There impossibleMember)) = absurd impossibleMember

||| Not a caller-side phase specification: the following producer fills
||| these observations from the native schedule and original prefix scans.
public export
record GroupForcing (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, last : SystemState name key value world error} {trace : Transitions initial last}
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace)
  (seed, later : RootCatalogEntry name key world error value) (cut : Nat) where
  constructor MkGroupForcing
  0 groupCatalog : scanRootCatalog 0 trail = [seed, later]
  0 groupStrictOrder : LT (catalogOrdinal seed) (catalogOrdinal later)
  0 groupFirstAnchor : anchorOf nameEq keyEq trail (catalogOrdinal seed) = Just cut
  0 groupLaterAnchor : anchorOf nameEq keyEq trail (catalogOrdinal later) = Just cut
  0 groupFirstSeed : keyForcedOrdinal nameEq keyEq trail (catalogOrdinal seed) = True
  0 groupLaterNotSeed : keyForcedOrdinal nameEq keyEq trail (catalogOrdinal later) = False

||| The suffix may have any number of checked Retires between or after the
||| two births. Only the original prefix supplies the first release and
||| absence of a local release for the second component.
public export
0 groupForcingFromRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, afterFirst, beforeSecond, afterSecond, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst beforeSecond} -> {post : Transitions afterSecond last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (before : RetireSpine nameEq keyEq later owner n past) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) beforeSecond = Just (OInsertTag, afterSecond)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  GroupForcing name key world error value nameEq keyEq
    (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck before nextCheck after)
    (MkRootCatalogEntry (transitionCount pre + 0) seed firstComp)
    (MkRootCatalogEntry (transitionCount past + S (transitionCount pre + 0)) later nextComp) (S (soleReleaseSlot ready))
groupForcingFromRelease {name} {key} {world} {error} {value} {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp}
  {pre} {past} {post} base ready skipNext firstCheck before nextCheck after =
  case twoBirthAnchorEquations nameEq keyEq actual seed later firstComp nextComp firstPosition nextPosition (soleReleaseSlot ready)
    strict found released absent of
    (firstAnchor, secondAnchor, firstForced, secondNotForced) =>
      MkGroupForcing found strict firstAnchor secondAnchor firstForced secondNotForced
  where
    0 firstPosition : Nat
    firstPosition = transitionCount pre + 0
    0 nextPosition : Nat
    nextPosition = transitionCount past + S firstPosition
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
        (appendTransitions past (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post))))
    actual = groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck before nextCheck after
    0 strict : LT firstPosition nextPosition
    strict = replace {p = LTE (S firstPosition)} (plusCommutative (S firstPosition) (transitionCount past)) (lteAddRight (S firstPosition))
    0 found : scanRootCatalog 0 actual = [MkRootCatalogEntry firstPosition seed firstComp, MkRootCatalogEntry nextPosition later nextComp]
    found = trans (fst (groupScheduleScans base firstCheck before nextCheck after firstComp firstPosition))
      (rewrite releasePrefixCatalog ready in Refl)
    0 released : scanReleaseOrdinals nameEq keyEq firstComp 0 firstPosition actual = [soleReleaseSlot ready]
    released = trans (snd (groupScheduleScans base firstCheck before nextCheck after firstComp firstPosition))
      (soleCompletedRelease ready firstPosition (lteAddRight (transitionCount pre)))
    0 absent : scanReleaseOrdinals nameEq keyEq nextComp 0 nextPosition actual = []
    absent = trans (snd (groupScheduleScans base firstCheck before nextCheck after nextComp nextPosition)) (skipNext nextPosition)

||| Native phase family at every placement of the second root, with the
||| same actual release cut. No target admission or target phases are input.
public export
0 groupSchedulePhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, afterFirst, beforeSecond, afterSecond, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst beforeSecond} -> {post : Transitions afterSecond last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (before : RetireSpine nameEq keyEq later owner n past) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) beforeSecond = Just (OInsertTag, afterSecond)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  RetireSchedulePhaseFamily nameEq keyEq
    (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck before nextCheck after)
groupSchedulePhases {name} {key} {world} {error} {value} {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp}
  {boundary} {last} {pre} {past} {post} base ready skipNext firstCheck before nextCheck after =
  case intervalFromPrefixTests nameEq keyEq base firstComp (soleReleaseSlot ready) (physicalReleaseBit ready) (releaseHistoryBit ready) of
    (actor ** interval) => phasesFromTwoBirths nameEq keyEq actor actual continuation Refl left right (soleReleaseSlot ready)
      (groupCatalog observed) (groupStrictOrder observed) (groupFirstSeed observed)
      (groupFirstAnchor observed) (groupLaterAnchor observed)
      (replace {p = \cut => LTE cut (catalogOrdinal left)} (releaseCompletesPrefix ready) (lteAddRight (transitionCount pre))) interval
  where
    0 left : RootCatalogEntry name key world error value
    left = MkRootCatalogEntry (transitionCount pre + 0) seed firstComp
    0 right : RootCatalogEntry name key world error value
    right = MkRootCatalogEntry (transitionCount past + S (transitionCount pre + 0)) later nextComp
    0 continuation : Transitions boundary last
    continuation = MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions past (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post))
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions pre continuation)
    actual = groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck before nextCheck after
    0 observed : GroupForcing name key world error value nameEq keyEq actual left right (S (soleReleaseSlot ready))
    observed = groupForcingFromRelease base ready skipNext firstCheck before nextCheck after

||| Extend the actual local second-root passage under the unchanged first
||| external birth. The first is matched, never skipped or swapped.
export
0 groupPassageStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {seed, later, owner : name} ->
  {firstComp, nextComp : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, afterFirst, cut, oldBefore, oldMiddle, oldEnd : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst cut} -> {post : Transitions oldMiddle oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (0 internal : All (\event => fst event = Just owner) (phaseEvents nameEq base)) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (earlier : RetireSpine nameEq keyEq later owner n past) ->
  (crossed : ForeignRetire name key world error value nameEq keyEq later owner cut oldBefore) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) oldBefore = Just (OInsertTag, oldMiddle)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  (kernel : RetirePassageKernel name key world error value nameEq keyEq later owner nextComp m {oldLocalEnd = oldMiddle} crossed after) ->
  (NativeRootPassage name key world error value
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions (appendTransitions past (MoreTransitions (foreignRetireEdge crossed) NoTransitions))
        (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post))))
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions past (MoreTransitions
        (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (swappedRootCheck (alternatePair kernel)))
        (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel))))))),
   SameExternalOrchestration nameEq
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions (appendTransitions past (MoreTransitions (foreignRetireEdge crossed) NoTransitions))
        (MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post))))
    (appendTransitions pre (MoreTransitions (Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck)
      (appendTransitions past (MoreTransitions
        (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (swappedRootCheck (alternatePair kernel)))
        (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel))))))))
groupPassageStep {nameEq} {keyEq} {seed} {later} {firstComp} {nextComp} {afterFirst} {pre} {past} {post}
  base internal firstCheck earlier crossed nextCheck after kernel =
  (rewrite appendTransitionsAssociative past (MoreTransitions (foreignRetireEdge crossed) NoTransitions) oldTail in
   rewrite sym (appendTransitionsAssociative pre (MoreTransitions firstEdge past) (MoreTransitions (foreignRetireEdge crossed) oldTail)) in
   rewrite sym (appendTransitionsAssociative pre (MoreTransitions firstEdge past) newTail) in
     retireKernelNativePassage (appendTransitions pre (MoreTransitions firstEdge past)) nextCheck kernel,
   prefixOwnedPreservesExternal nameEq owner base internal
     (MoreTransitions firstEdge (appendTransitions (appendTransitions past (MoreTransitions (foreignRetireEdge crossed) NoTransitions)) oldTail))
     (MoreTransitions firstEdge (appendTransitions past newTail))
     (MatchExternalInput (OInsert seed Root firstComp) firstEdge _ (RootInsertStep Refl) firstEdge _ (RootInsertStep Refl) Refl Refl
       (snd (retireReassociateStep (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd afterFirst)
         [] earlier crossed nextCheck after kernel))))
  where
    0 firstEdge : Transition boundary afterFirst
    firstEdge = Fired nameEq keyEq (OInsert seed Root firstComp) OInsertTag firstCheck
    0 oldTail : Transitions oldBefore oldEnd
    oldTail = MoreTransitions (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag nextCheck) post
    0 newTail : Transitions cut (replayedRetireEnd (alternateSuffix kernel))
    newTail = MoreTransitions
      (Fired nameEq keyEq (OInsert later Root nextComp) OInsertTag (swappedRootCheck (alternatePair kernel)))
      (MoreTransitions (foreignRetireEdge (swappedRetire (alternatePair kernel))) (replayedRetireTrace (alternateSuffix kernel)))

||| Terminal path: the second root is actually adjacent to the first, which
||| has stayed at the release cut. The remaining retirement run is native.
public export
record GroupNormalization (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (seed, later, owner : name)
  (firstComp, nextComp : Component key value world error) (steps : Nat)
  {initial, boundary, afterFirst, oldEnd : SystemState name key value world error}
  {pre : Transitions initial boundary} {oldTrace : Transitions initial oldEnd}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre)
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst))
  (start : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value oldTrace) where
  constructor MkGroupNormalization
  groupAfterSecond : SystemState name key value world error
  groupEnd : SystemState name key value world error
  0 groupSecondCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) afterFirst = Just (OInsertTag, groupAfterSecond)
  groupSuffixCount : Nat
  groupSuffix : Transitions groupAfterSecond groupEnd
  groupSuffixRun : RetireSpine nameEq keyEq later owner groupSuffixCount groupSuffix
  0 groupPath : RetirePhasePath nameEq keyEq steps start
    (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck
      (RetireEmpty afterFirst) groupSecondCheck groupSuffixRun)

||| Iterate by the strict prefix of the original retirement spine. The two
||| roots' order is fixed, and each intermediate vertex derives both phases
||| from the common literal release prefix.
public export
0 straightenOrderedBirths : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (seed, later, owner : name) ->
  (firstComp, nextComp : Component key value world error) -> {n, m : Nat} ->
  {initial, boundary, afterFirst, beforeSecond, afterSecond, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions afterFirst beforeSecond} -> {post : Transitions afterSecond last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner firstComp base) ->
  (0 skipNext : (bound : Nat) -> scanReleaseOrdinals nameEq keyEq nextComp 0 bound base = []) ->
  (0 firstCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert seed Root firstComp) boundary = Just (OInsertTag, afterFirst)) ->
  (before : RetireSpine nameEq keyEq later owner n past) ->
  (0 nextCheck : checkedApplyAction @{nameEq} @{keyEq} (OInsert later Root nextComp) beforeSecond = Just (OInsertTag, afterSecond)) ->
  (after : RetireSpine nameEq keyEq later owner m post) ->
  GroupNormalization name key world error value nameEq keyEq seed later owner firstComp nextComp n base firstCheck
    (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck before nextCheck after)
straightenOrderedBirths nameEq keyEq seed later owner firstComp nextComp {m} {afterSecond} {last} {post}
  base ready skipNext firstCheck (RetireEmpty state) nextCheck after =
  MkGroupNormalization afterSecond last nextCheck m post after
    (RetirePathAtCut (groupSchedule {nameEq} {keyEq} {seed} {later} {owner} {firstComp} {nextComp} base firstCheck (RetireEmpty state) nextCheck after)
      (groupSchedulePhases base ready skipNext firstCheck (RetireEmpty state) nextCheck after))
straightenOrderedBirths nameEq keyEq seed later owner firstComp nextComp
  base ready skipNext firstCheck (RetireSnoc earlier crossed) nextCheck after =
  case constructRetirePassageKernel nameEq keyEq later owner nextComp crossed nextCheck after of
    MkRetirePassageKernel pair replayed =>
      case straightenOrderedBirths nameEq keyEq seed later owner firstComp nextComp base ready skipNext firstCheck earlier
        (swappedRootCheck pair) (prependRetireSpine (swappedRetire pair) (replayedRetireRun replayed)) of
        MkGroupNormalization rightAfter end newRoot count restTrace rest path =>
          case groupPassageStep base (releasePrefixOwned ready) firstCheck earlier crossed nextCheck after (MkRetirePassageKernel pair replayed) of
            (physical, external) => MkGroupNormalization rightAfter end newRoot count restTrace rest
              (RetirePathAdvance physical external (replayedRetireEndpoint replayed)
                (groupSchedulePhases base ready skipNext firstCheck (RetireSnoc earlier crossed) nextCheck after) path)
