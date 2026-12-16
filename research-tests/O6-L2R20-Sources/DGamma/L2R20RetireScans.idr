module DGamma.L2R20RetireScans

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
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R9OrdinalScan
import DGamma.L2R10PhaseScan
import DGamma.L2R19PrefixPhases
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Partition the actual root catalog and bounded key-release scan at a
||| literal native cut. The right scan begins at the physical shifted offset.
export
0 retireNativeScanAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cutState, last : SystemState name key value world error} ->
  {pre : Transitions first cutState} -> {post : Transitions cutState last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (component : Component key value world error) ->
  (offset, bound : Nat) ->
  (prefixTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (suffix : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value post) ->
  (scanRootCatalog offset (appendAvailability prefixTrail suffix) =
    scanRootCatalog offset prefixTrail ++ scanRootCatalog (transitionCount pre + offset) suffix,
   scanReleaseOrdinals nameEq keyEq component offset bound (appendAvailability prefixTrail suffix) =
    scanReleaseOrdinals nameEq keyEq component offset bound prefixTrail ++
      scanReleaseOrdinals nameEq keyEq component (transitionCount pre + offset) bound suffix)
retireNativeScanAppend nameEq keyEq component offset bound
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) suffix = (Refl, Refl)
retireNativeScanAppend nameEq keyEq component offset bound
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later) suffix =
  combine (retireNativeScanAppend nameEq keyEq component (S offset) bound later suffix)
  where
    0 catalogHead : (act : Action name key value world error) -> (left, right : List (RootCatalogEntry name key world error value)) ->
      rootCatalogStep offset act (left ++ right) = rootCatalogStep offset act left ++ right
    catalogHead (OInsert actor Root comp) left right = Refl
    catalogHead (OInsert actor (ChildOf parent) comp) left right = Refl
    catalogHead (ORetire actor) left right = Refl
    catalogHead (ORemove actor) left right = Refl
    catalogHead (LBegin actor) left right = Refl
    catalogHead (LAdvance actor) left right = Refl
    catalogHead (LDivert actor) left right = Refl
    catalogHead (LUnload actor) left right = Refl
    catalogHead (LLeave actor) left right = Refl
    0 releaseAtGuard : (seen : Bool) ->
      (0 observed : (offset < bound && ownChildReleaseStep nameEq keyEq component source action) = seen) ->
      (0 next : scanReleaseOrdinals nameEq keyEq component (S offset) bound (appendAvailability later suffix) =
        scanReleaseOrdinals nameEq keyEq component (S offset) bound later ++
          scanReleaseOrdinals nameEq keyEq component (transitionCount rest + S offset) bound suffix) ->
      scanReleaseOrdinals nameEq keyEq component offset bound (appendAvailability
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later) suffix) =
        scanReleaseOrdinals nameEq keyEq component offset bound
          (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later) ++
          scanReleaseOrdinals nameEq keyEq component (S (transitionCount rest + offset)) bound suffix
    releaseAtGuard False observed next = rewrite observed in trans next
      (cong (\start => scanReleaseOrdinals nameEq keyEq component (S offset) bound later ++
        scanReleaseOrdinals nameEq keyEq component start bound suffix) (sym (plusSuccRightSucc (transitionCount rest) offset)))
    releaseAtGuard True observed next = rewrite observed in cong (offset ::) (trans next
      (cong (\start => scanReleaseOrdinals nameEq keyEq component (S offset) bound later ++
        scanReleaseOrdinals nameEq keyEq component start bound suffix) (sym (plusSuccRightSucc (transitionCount rest) offset))))
    0 combine :
      (scanRootCatalog (S offset) (appendAvailability later suffix) =
        scanRootCatalog (S offset) later ++ scanRootCatalog (transitionCount rest + S offset) suffix,
       scanReleaseOrdinals nameEq keyEq component (S offset) bound (appendAvailability later suffix) =
        scanReleaseOrdinals nameEq keyEq component (S offset) bound later ++
          scanReleaseOrdinals nameEq keyEq component (transitionCount rest + S offset) bound suffix) ->
      (scanRootCatalog offset (appendAvailability (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later) suffix) =
        scanRootCatalog offset (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later) ++
          scanRootCatalog (S (transitionCount rest + offset)) suffix,
       scanReleaseOrdinals nameEq keyEq component offset bound (appendAvailability (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later) suffix) =
        scanReleaseOrdinals nameEq keyEq component offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest later) ++
          scanReleaseOrdinals nameEq keyEq component (S (transitionCount rest + offset)) bound suffix)
    combine (catalog, releases) =
      (trans (cong (rootCatalogStep offset action) catalog)
         (trans (catalogHead action (scanRootCatalog (S offset) later) (scanRootCatalog (transitionCount rest + S offset) suffix))
           (cong (\start => rootCatalogStep offset action (scanRootCatalog (S offset) later) ++ scanRootCatalog start suffix)
             (sym (plusSuccRightSucc (transitionCount rest) offset)))),
       releaseAtGuard (offset < bound && ownChildReleaseStep nameEq keyEq component source action) Refl releases)

||| No birth, no key release, and exact consecutive physical length on a
||| checked retire run. These are prover-produced facts at arbitrary offsets.
export
0 retireSpineScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {root, owner : name} -> {n : Nat} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (component : Component key value world error) ->
  (offset, bound : Nat) -> (run : RetireSpine nameEq keyEq root owner n trace) ->
  (transitionCount trace = n,
   scanRootCatalog offset (retireSpineTrail run) = [],
   scanReleaseOrdinals nameEq keyEq component offset bound (retireSpineTrail run) = [])
retireSpineScans nameEq keyEq component offset bound (RetireEmpty state) = (Refl, Refl, Refl)
retireSpineScans nameEq keyEq component offset bound (RetireSnoc {cut} {last} {pre} earlier latest) =
  case retireSpineScans nameEq keyEq component offset bound earlier of
    (size, noCatalog, noRelease) =>
      (trans (snocCount pre (foreignRetireEdge latest)) (cong S size),
       trans (fst scans) (rewrite noCatalog in Refl),
       trans (snd scans) (rewrite noRelease in rewrite andFalseFalse (transitionCount pre + offset < bound) in Refl))
  where
    0 scans :
      (scanRootCatalog offset (retireSpineTrail (RetireSnoc earlier latest)) =
        scanRootCatalog offset (retireSpineTrail earlier) ++
          scanRootCatalog (transitionCount pre + offset)
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut (foreignRetireEdge latest) NoTransitions
              (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd last)),
       scanReleaseOrdinals nameEq keyEq component offset bound (retireSpineTrail (RetireSnoc earlier latest)) =
        scanReleaseOrdinals nameEq keyEq component offset bound (retireSpineTrail earlier) ++
          scanReleaseOrdinals nameEq keyEq component (transitionCount pre + offset) bound
            (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut (foreignRetireEdge latest) NoTransitions
              (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd last)))
    scans = retireNativeScanAppend nameEq keyEq component offset bound (retireSpineTrail earlier)
      (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep cut (foreignRetireEdge latest) NoTransitions
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd last))
    0 snocCount : {start, middle, end : SystemState name key value world error} ->
      (old : Transitions start middle) -> (edge : Transition middle end) ->
      transitionCount (appendTransitions old (MoreTransitions edge NoTransitions)) = S (transitionCount old)
    snocCount NoTransitions edge = Refl
    snocCount (MoreTransitions firstEdge rest) edge = cong S (snocCount rest edge)

||| Local inputs for the one-root strategy. All tests are about the SAME
||| release-complete prefix, with no reference to a later schedule, target
||| phase, next move, or normalizer. This domain has one relevant release.
public export
record ReleaseCompletePrefix (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (owner : name)
  (component : Component key value world error)
  {initial, boundary : SystemState name key value world error} {pre : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) where
  constructor MkReleaseCompletePrefix
  soleReleaseSlot : Nat
  0 releaseCompletesPrefix : transitionCount pre = S soleReleaseSlot
  0 releasePrefixCatalog : scanRootCatalog 0 base = []
  0 releasePrefixOwned : All (\event => fst event = Just owner) (phaseEvents nameEq base)
  0 soleCompletedRelease : (cut : Nat) -> (0 afterPrefix : LTE (transitionCount pre) cut) ->
    scanReleaseOrdinals nameEq keyEq component 0 cut base = [soleReleaseSlot]
  0 physicalReleaseBit : elemDec @{the (DecEq Nat) %search} soleReleaseSlot (releaseOrdinalScan nameEq keyEq component base) = True
  0 releaseHistoryBit : prefixHistoryCheck nameEq soleReleaseSlot (phaseEvents nameEq base) = True

||| Reify a reached schedule with one checked root in the retire run. The
||| prefix is literal, and the two run indices identify all source states.
public export
0 retireRootSchedule : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, beforeRoot, afterRoot, finalState : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions boundary beforeRoot} ->
  {after : Transitions afterRoot finalState} ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre ->
  RetireSpine nameEq keyEq root owner n past ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) beforeRoot = Just (OInsertTag, afterRoot)) ->
  RetireSpine nameEq keyEq root owner m after ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
    (appendTransitions pre (appendTransitions past
      (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag checked) after)))
retireRootSchedule {nameEq} {keyEq} {root} {component} {beforeRoot} {after}
  base before checked later = appendAvailability base (appendAvailability (retireSpineTrail before)
    (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep beforeRoot
      (Fired nameEq keyEq (OInsert root Root component) OInsertTag checked) after (retireSpineTrail later)))

||| Derive each side's actual catalog and release input to its maximum.
||| Whatever the retire run length and root coordinate, no retire edge can
||| add a root or a release. The released prefix is long enough on both sides.
export
0 retireScheduleScans : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, beforeRoot, afterRoot, finalState : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions boundary beforeRoot} ->
  {after : Transitions afterRoot finalState} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner component base) ->
  (before : RetireSpine nameEq keyEq root owner n past) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) beforeRoot = Just (OInsertTag, afterRoot)) ->
  (post : RetireSpine nameEq keyEq root owner m after) ->
  (scanRootCatalog 0 (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base before checked post) =
    [MkRootCatalogEntry (transitionCount past + (transitionCount pre + 0)) root component],
   scanReleaseOrdinals nameEq keyEq component 0 (transitionCount past + (transitionCount pre + 0))
     (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base before checked post) = [soleReleaseSlot ready],
   LTE (S (soleReleaseSlot ready)) (transitionCount past + (transitionCount pre + 0)))
retireScheduleScans {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {owner} {component}
  {beforeRoot} {afterRoot} {finalState} {pre} {past} {after} base ready before checked post =
  (trans (fst outer) (rewrite releasePrefixCatalog ready in
     trans (fst inner) (rewrite fst (snd pastFacts) in rewrite fst (snd postFacts) in Refl)),
   trans (snd outer) (rewrite soleCompletedRelease ready ordinal pastBase in
     rewrite snd inner in rewrite snd (snd pastFacts) in
     rewrite andFalseFalse (ordinal < ordinal) in rewrite snd (snd postFacts) in Refl),
   replace {p = \bound => LTE bound ordinal} (releaseCompletesPrefix ready) pastBase)
  where
    baseOffset : Nat
    baseOffset = transitionCount pre + 0
    ordinal : Nat
    ordinal = transitionCount past + baseOffset
    0 pastBase : LTE (transitionCount pre) ordinal
    pastBase = replace {p = \at => LTE (transitionCount pre) (transitionCount past + at)}
      (sym (plusZeroRightNeutral (transitionCount pre)))
      (replace {p = LTE (transitionCount pre)} (plusCommutative (transitionCount pre) (transitionCount past))
        (lteAddRight {m = transitionCount past} (transitionCount pre)))
    0 rootTail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (MoreTransitions (Fired {before = beforeRoot} {afterState = afterRoot} nameEq keyEq (OInsert root Root component) OInsertTag checked) after)
    rootTail = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep beforeRoot
      (Fired nameEq keyEq (OInsert root Root component) OInsertTag checked) after (retireSpineTrail post)
    0 outer :
      (scanRootCatalog 0 (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base before checked post) = scanRootCatalog 0 base ++
        scanRootCatalog baseOffset (appendAvailability (retireSpineTrail before) rootTail),
       scanReleaseOrdinals nameEq keyEq component 0 ordinal (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base before checked post) =
        scanReleaseOrdinals nameEq keyEq component 0 ordinal base ++
          scanReleaseOrdinals nameEq keyEq component baseOffset ordinal (appendAvailability (retireSpineTrail before) rootTail))
    outer = retireNativeScanAppend nameEq keyEq component 0 ordinal base (appendAvailability (retireSpineTrail before) rootTail)
    0 inner :
      (scanRootCatalog baseOffset (appendAvailability (retireSpineTrail before) rootTail) =
        scanRootCatalog baseOffset (retireSpineTrail before) ++ scanRootCatalog ordinal rootTail,
       scanReleaseOrdinals nameEq keyEq component baseOffset ordinal (appendAvailability (retireSpineTrail before) rootTail) =
        scanReleaseOrdinals nameEq keyEq component baseOffset ordinal (retireSpineTrail before) ++
          scanReleaseOrdinals nameEq keyEq component ordinal ordinal rootTail)
    inner = retireNativeScanAppend nameEq keyEq component baseOffset ordinal (retireSpineTrail before) rootTail
    0 pastFacts : (transitionCount past = n, scanRootCatalog baseOffset (retireSpineTrail before) = [],
      scanReleaseOrdinals nameEq keyEq component baseOffset ordinal (retireSpineTrail before) = [])
    pastFacts = retireSpineScans nameEq keyEq component baseOffset ordinal before
    0 postFacts : (transitionCount after = m, scanRootCatalog (S ordinal) (retireSpineTrail post) = [],
      scanReleaseOrdinals nameEq keyEq component (S ordinal) ordinal (retireSpineTrail post) = [])
    postFacts = retireSpineScans nameEq keyEq component (S ordinal) ordinal post

||| Convert the derived actual singleton catalog and release scan into this
||| side's exact maximum and independent key-seed observation.
export
0 singletonReleaseAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) -> (component : Component key value world error) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (ordinal, slot : Nat) ->
  (0 actualCatalog : scanRootCatalog 0 trail = [MkRootCatalogEntry ordinal root component]) ->
  (0 actualRelease : scanReleaseOrdinals nameEq keyEq component 0 ordinal trail = [slot]) ->
  (anchorOf nameEq keyEq trail ordinal = Just (S slot), keyForcedOrdinal nameEq keyEq trail ordinal = True)
singletonReleaseAnchor nameEq keyEq root component trail ordinal slot actualCatalog actualRelease =
  (rewrite actualCatalog in rewrite natAtMostSelf ordinal in rewrite actualRelease in Refl,
   rewrite actualCatalog in rewrite natEqSelf ordinal in rewrite actualRelease in Refl)
  where
    0 natAtMostSelf : (n : Nat) -> (n <= n) = True
    natAtMostSelf Z = Refl
    natAtMostSelf (S k) = natAtMostSelf k
    0 natEqSelf : (n : Nat) -> (n == n) = True
    natEqSelf Z = Refl
    natEqSelf (S k) = natEqSelf k

||| Complete forced-phase family at ANY attained position of this schedule.
||| The prefix supplies only local tests. The seed/maximum and release-before-
||| birth order are derived on the actual trail, then T9's interval decoder
||| and prefix interval transport construct the physical core. No target test.
export
0 retireSchedulePhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {root, owner : name} ->
  {component : Component key value world error} -> {n, m : Nat} ->
  {initial, boundary, beforeRoot, afterRoot, finalState : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {past : Transitions boundary beforeRoot} ->
  {after : Transitions afterRoot finalState} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value nameEq keyEq owner component base) ->
  (before : RetireSpine nameEq keyEq root owner n past) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) beforeRoot = Just (OInsertTag, afterRoot)) ->
  (post : RetireSpine nameEq keyEq root owner m after) ->
  (item : RootCatalogEntry name key world error value) ->
  (0 member : Elem item (scanRootCatalog 0 (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base before checked post))) ->
  (0 forced : ForcedOnTrace nameEq keyEq (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base before checked post) (catalogOrdinal item)) ->
  ForcedRootPhase name key world error value nameEq keyEq
    (retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base before checked post) item
retireSchedulePhases {name} {key} {world} {error} {value} {nameEq} {keyEq} {root} {owner} {component}
  {initial} {finalState} {past} {pre} {after} base ready before checked post item member forced =
  case retireScheduleScans base ready before checked post of
    (catalog, releases, ordered) =>
      replace {p = ForcedRootPhase name key world error value nameEq keyEq actualTrail}
        (onlyMember item selected (replace {p = Elem item} catalog member))
        (phaseForSoleRoot catalog releases ordered)
  where
    ordinal : Nat
    ordinal = transitionCount past + (transitionCount pre + 0)
    selected : RootCatalogEntry name key world error value
    selected = MkRootCatalogEntry ordinal root component
    0 continuation : Transitions boundary finalState
    continuation = appendTransitions past (MoreTransitions (Fired nameEq keyEq (OInsert root Root component) OInsertTag checked) after)
    0 actualTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions pre continuation)
    actualTrail = retireRootSchedule {nameEq} {keyEq} {root} {owner} {component} base before checked post
    0 onlyMember : {a : Type} -> (wanted, actual : a) -> Elem wanted [actual] -> actual = wanted
    onlyMember _ _ Here = Refl
    onlyMember _ _ (There missing) = absurd missing
    0 phaseForSoleRoot : (0 catalog : scanRootCatalog 0 actualTrail = [selected]) ->
      (0 releases : scanReleaseOrdinals nameEq keyEq component 0 ordinal actualTrail = [soleReleaseSlot ready]) ->
      (0 ordered : LTE (S (soleReleaseSlot ready)) ordinal) ->
      ForcedRootPhase name key world error value nameEq keyEq actualTrail selected
    phaseForSoleRoot catalog releases ordered =
      case singletonReleaseAnchor nameEq keyEq root component actualTrail ordinal (soleReleaseSlot ready) catalog releases of
        (anchor, seed) =>
          case intervalFromPrefixTests nameEq keyEq base component (soleReleaseSlot ready)
            (physicalReleaseBit ready) (releaseHistoryBit ready) of
            (actor ** interval) => phaseFromPreservedPrefixInterval nameEq keyEq actualTrail continuation Refl
              selected selected (soleReleaseSlot ready) actor
              (replace {p = Elem selected} (sym catalog) Here) reflexive seed anchor ordered interval
