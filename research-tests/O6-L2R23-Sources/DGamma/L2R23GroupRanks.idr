module DGamma.L2R23GroupRanks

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
import DGamma.L2R20RetireScans
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22GroupMeasure
import Data.Bool
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Every member's actual old scanner maximum is the immutable release
||| cut. This is obtained from the native group source, not a phase oracle.
export
0 nativeGroupCommonAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, owner : name} -> {seedComp : Component key value world error} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {post : Transitions first last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (run : ObservedGroupTail name key world error value ne ke base post) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck run))) ->
  anchorOf ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck run)
    (catalogOrdinal entry) = Just (S (soleReleaseSlot ready))
nativeGroupCommonAnchor {name} {key} {world} {error} {value} {ne} {ke} {seed} {seedComp} {pre} {post} base ready seedCheck run entry member =
  inheritedAnchorAt ne ke whole seedEntry restEntries (soleReleaseSlot ready) (catalogOrdinal entry)
    catalog (seedLe entry (replace {p = Elem entry} catalog member)) release noOther
  where
    0 whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions pre (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) post))
    whole = orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck run
    0 seedEntry : RootCatalogEntry name key world error value
    seedEntry = MkRootCatalogEntry (transitionCount pre + 0) seed seedComp
    0 restEntries : List (RootCatalogEntry name key world error value)
    restEntries = scanRootCatalog (S (catalogOrdinal seedEntry)) (observedGroupTrail run)
    0 catalog : scanRootCatalog 0 whole = seedEntry :: restEntries
    catalog = fst (orderedWholeScans base ready seedCheck run seedComp (catalogOrdinal seedEntry))
    0 release : scanReleaseOrdinals ne ke seedComp 0 (catalogOrdinal seedEntry) whole = [soleReleaseSlot ready]
    release = trans (snd (orderedWholeScans base ready seedCheck run seedComp (catalogOrdinal seedEntry)))
      (soleCompletedRelease ready (catalogOrdinal seedEntry) (lteAddRight (transitionCount pre)))
    0 noOther : (r : RootCatalogEntry name key world error value) -> (0 found : Elem r restEntries) ->
      scanReleaseOrdinals ne ke (catalogComponent r) 0 (catalogOrdinal r) whole = []
    noOther r found = trans (snd (orderedWholeScans base ready seedCheck run (catalogComponent r) (catalogOrdinal r)))
      (snd (actualLaterMembers run (S (catalogOrdinal seedEntry)) r found) (catalogOrdinal r))
    0 seedLe : (r : RootCatalogEntry name key world error value) -> (0 found : Elem r (seedEntry :: restEntries)) ->
      LTE (catalogOrdinal seedEntry) (catalogOrdinal r)
    seedLe _ Here = reflexive
    seedLe r (There found) = lteSuccLeft (fst (actualLaterMembers run (S (catalogOrdinal seedEntry)) r found))

||| A finite catalog in strict physical order (successor of the preceding
||| ordinal is the next lower bound). Derived below from the native scan.
public export
data SlotOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> List (RootCatalogEntry name key world error value) -> Type where
  SlotEnd : {name, key, world, error : Type} -> {value : key -> Type} -> {floor : Nat} ->
    SlotOrder {name} {key} {world} {error} {value} floor []
  SlotBirth : {name, key, world, error : Type} -> {value : key -> Type} -> {floor : Nat} ->
    {entry : RootCatalogEntry name key world error value} -> {later : List (RootCatalogEntry name key world error value)} ->
    (0 atOrAfter : LTE floor (catalogOrdinal entry)) ->
    SlotOrder (S (catalogOrdinal entry)) later -> SlotOrder floor (entry :: later)

||| Strengthen the statement by admitting a looser lower bound, without
||| changing any catalog member or its physical ordinal.
export
0 weakenSlotFloor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {low, high : Nat} -> {cat : List (RootCatalogEntry name key world error value)} ->
  (0 floor : LTE low high) -> SlotOrder high cat -> SlotOrder low cat
weakenSlotFloor floor SlotEnd = SlotEnd
weakenSlotFloor floor (SlotBirth high next) = SlotBirth (transitive floor high) next

||| The actual physical catalog is strictly increasing with respect to the
||| input scan offset. Only a native Root OInsert contributes an entry.
export
0 nativeSlotOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (start : Nat) -> (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  SlotOrder start (scanRootCatalog start trail)
nativeSlotOrder start (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = SlotEnd
nativeSlotOrder {name} {key} {world} {error} {value} start
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired ne ke action tag checked) rest tail) =
  classify action (nativeSlotOrder (S start) tail)
  where
    0 classify : (a : Action name key value world error) ->
      SlotOrder (S start) (scanRootCatalog (S start) tail) ->
      SlotOrder start (rootCatalogStep start a (scanRootCatalog (S start) tail))
    classify (OInsert root Root component) ordered = SlotBirth reflexive ordered
    classify (OInsert child (ChildOf parent) component) ordered = weakenSlotFloor (lteSuccRight reflexive) ordered
    classify (ORetire actor) ordered = weakenSlotFloor (lteSuccRight reflexive) ordered
    classify (ORemove actor) ordered = weakenSlotFloor (lteSuccRight reflexive) ordered
    classify (LBegin actor) ordered = weakenSlotFloor (lteSuccRight reflexive) ordered
    classify (LAdvance actor) ordered = weakenSlotFloor (lteSuccRight reflexive) ordered
    classify (LDivert actor) ordered = weakenSlotFloor (lteSuccRight reflexive) ordered
    classify (LUnload actor) ordered = weakenSlotFloor (lteSuccRight reflexive) ordered
    classify (LLeave actor) ordered = weakenSlotFloor (lteSuccRight reflexive) ordered

||| Ordered root rank is a physical minimum slot relative to the immutable
||| floor, independently of any saturating Nat subtraction.
export
0 rankLowerBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {floor : Nat} -> {entries : List (RootCatalogEntry name key world error value)} ->
  {entry : RootCatalogEntry name key world error value} ->
  SlotOrder floor entries -> (0 appears : Elem entry entries) -> LTE floor (catalogOrdinal entry)
rankLowerBound SlotEnd appears = absurd appears
rankLowerBound (SlotBirth afterFloor more) Here = afterFloor
rankLowerBound (SlotBirth afterFloor more) (There later) = transitive afterFloor (lteSuccLeft (rankLowerBound more later))

||| Consume the propositional order before using the executable Nat guard.
export
0 rankComparison : (x, y : Nat) ->
  ((0 earlier : LT x y) -> (x < y) = True, (0 notEarlier : LTE y x) -> (x < y) = False)
rankComparison Z Z = (\earlier => absurd earlier, \_ => Refl)
rankComparison Z (S y) = (\_ => Refl, \later => absurd later)
rankComparison (S x) Z = (\earlier => absurd earlier, \_ => Refl)
rankComparison (S x) (S y) = (\(LTESucc earlier) => fst (rankComparison x y) earlier,
  \(LTESucc later) => snd (rankComparison x y) later)

||| If the selection is at or below the catalog floor, no physical entry
||| passes the earlier-position filter.
export
0 noEarlierBelowFloor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {floor : Nat} -> {entries : List (RootCatalogEntry name key world error value)} ->
  (chosen : Nat) -> (0 early : LTE chosen floor) -> SlotOrder floor entries ->
  filter (\entry => catalogOrdinal entry < chosen) entries = []
noEarlierBelowFloor chosen early SlotEnd = Refl
noEarlierBelowFloor chosen early (SlotBirth {entry} {later} atFloor afterHead) =
  trans (filterObservedHead (\item => catalogOrdinal item < chosen) entry later False
    (snd (rankComparison (catalogOrdinal entry) chosen) (transitive early atFloor)))
    (noEarlierBelowFloor chosen (lteSuccRight (transitive early atFloor)) afterHead)

||| Physical rank prefix identifies the exact list of earlier roots, not
||| any set cardinality (several distinct roots may share the same cut).
public export
0 earlierInCatalog : {item : Type} -> {entry : item} -> {entries : List item} -> Elem entry entries -> List item
earlierInCatalog Here = []
earlierInCatalog (There {y} later) = y :: earlierInCatalog later

||| Cutting the generated catalog at a physical ordinal yields exactly the
||| earlier members from that member's own ordered position.
export
0 filterEarlierRanks : {name, key, world, error : Type} -> {value : key -> Type} ->
  {floor : Nat} -> {entries : List (RootCatalogEntry name key world error value)} ->
  (selected : RootCatalogEntry name key world error value) ->
  SlotOrder floor entries -> (0 member : Elem selected entries) ->
  filter (\entry => catalogOrdinal entry < catalogOrdinal selected) entries = earlierInCatalog member
filterEarlierRanks selected SlotEnd member = absurd member
filterEarlierRanks selected (SlotBirth {later} atFloor rest) Here =
  trans (filterObservedHead (\item => catalogOrdinal item < catalogOrdinal selected) selected later False
    (snd (rankComparison (catalogOrdinal selected) (catalogOrdinal selected)) reflexive))
    (noEarlierBelowFloor (catalogOrdinal selected) (lteSuccRight reflexive) rest)
filterEarlierRanks selected (SlotBirth {entry} {later} atFloor rest) (There member) =
  trans (filterObservedHead (\item => catalogOrdinal item < catalogOrdinal selected) entry later True
    (fst (rankComparison (catalogOrdinal entry) (catalogOrdinal selected)) (rankLowerBound rest member)))
    (cong (entry ::) (filterEarlierRanks selected rest member))

||| All earlier same-anchor members are exactly the physical earlier prefix;
||| an earlier different-anchor/nonforced blocker cannot occur here.
export
0 sharedCutFilters : {item : Type} ->
  (pos : item -> Nat) -> (anchor : Nat -> Maybe Nat) -> (entries : List item) ->
  (cut, chosen : Nat) -> (0 chosenCut : anchor chosen = Just cut) ->
  (0 each : (entry : item) -> (0 found : Elem entry entries) -> anchor (pos entry) = Just cut) ->
  (filter (\e => pos e < chosen && anchor (pos e) == anchor chosen) entries = filter (\e => pos e < chosen) entries,
   filter (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) entries = [])
sharedCutFilters pos anchor [] cut chosen chosenCut each = (Refl, Refl)
sharedCutFilters {item} pos anchor (entry :: rest) cut chosen chosenCut each =
  observe (pos entry < chosen) Refl (sharedCutFilters pos anchor rest cut chosen chosenCut
    (\e, found => each e (There found)))
  where
    0 reflexiveNatEq : (n : Nat) -> (n == n) = True
    reflexiveNatEq Z = Refl
    reflexiveNatEq (S n) = reflexiveNatEq n
    0 same : (anchor (pos entry) == anchor chosen) = True
    same = rewrite each entry Here in rewrite chosenCut in reflexiveNatEq cut
    0 observe : (seen : Bool) -> (0 actual : (pos entry < chosen) = seen) ->
      (filter (\e => pos e < chosen && anchor (pos e) == anchor chosen) rest = filter (\e => pos e < chosen) rest,
       filter (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) rest = []) ->
      (filter (\e => pos e < chosen && anchor (pos e) == anchor chosen) (entry :: rest) = filter (\e => pos e < chosen) (entry :: rest),
       filter (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) (entry :: rest) = [])
    observe False actual (sameLater, differentLater) =
      (trans (filterObservedHead (\e => pos e < chosen && anchor (pos e) == anchor chosen) entry rest False (rewrite actual in Refl))
        (trans sameLater (sym (filterObservedHead (\e => pos e < chosen) entry rest False actual))),
       trans (filterObservedHead (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) entry rest False (rewrite actual in Refl)) differentLater)
    observe True actual (sameLater, differentLater) =
      (trans (filterObservedHead (\e => pos e < chosen && anchor (pos e) == anchor chosen) entry rest True (rewrite actual in same))
        (trans (cong (entry ::) sameLater) (sym (filterObservedHead (\e => pos e < chosen) entry rest True actual))),
       trans (filterObservedHead (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) entry rest False
        (rewrite actual in rewrite same in Refl)) differentLater)

||| The exact target of any root in a compiled strictly ordered same-cut
||| catalog. The caller supplies only scanner-owned anchors; no rank, lower
||| bound flag, admitted-motion or destination premise is supplied here.
export
0 targetAtNativeRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (cut : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 allAnchored : (e : RootCatalogEntry name key world error value) -> (0 inCatalog : Elem e (scanRootCatalog 0 trail)) ->
    anchorOf ne ke trail (catalogOrdinal e) = Just cut) ->
  (selected : RootCatalogEntry name key world error value) -> (0 member : Elem selected (scanRootCatalog 0 trail)) ->
  targetPosition ne ke trail (catalogOrdinal selected) = cut + length (earlierInCatalog member)
targetAtNativeRank ne ke cut trail allAnchored selected member =
  case sharedCutFilters catalogOrdinal (anchorOf ne ke trail) (scanRootCatalog 0 trail) cut (catalogOrdinal selected)
    (allAnchored selected member) allAnchored of
    (sameAnchor, noDifferent) => targetFromObservedRanks ne ke trail (catalogOrdinal selected) cut (earlierInCatalog member)
      (allAnchored selected member) (trans sameAnchor (filterEarlierRanks selected (nativeSlotOrder 0 trail) member)) noDifferent

||| A prefix rank has its true non-saturating physical lower bound, provided
||| the compiled first root sits on or after the seed cut.
export
0 rankPhysicalFloor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {floor : Nat} -> {entries : List (RootCatalogEntry name key world error value)} ->
  {entry : RootCatalogEntry name key world error value} ->
  SlotOrder floor entries -> (0 appears : Elem entry entries) ->
  LTE (floor + length (earlierInCatalog appears)) (catalogOrdinal entry)
rankPhysicalFloor SlotEnd appears = absurd appears
rankPhysicalFloor {floor} (SlotBirth afterFloor later) Here =
  replace {p = \low => LTE low (catalogOrdinal entry)} (sym (plusZeroRightNeutral floor)) afterFloor
rankPhysicalFloor {floor} (SlotBirth {entry = head} atFloor afterHead) (There later) =
  replace {p = \low => LTE low (catalogOrdinal entry)} (plusSuccRightSucc floor (length (earlierInCatalog later)))
    (transitive (plusBelow (S floor) (S (catalogOrdinal head)) (length (earlierInCatalog later)) (LTESucc atFloor))
      (rankPhysicalFloor afterHead later))
  where
    0 plusBelow : (a, b, suffix : Nat) -> (0 order : LTE a b) -> LTE (a + suffix) (b + suffix)
    plusBelow Z b suffix order = replace {p = LTE suffix} (plusCommutative suffix b) (lteAddRight suffix)
    plusBelow (S a) Z suffix order = absurd order
    plusBelow (S a) (S b) suffix (LTESucc order) = LTESucc (plusBelow a b suffix order)
