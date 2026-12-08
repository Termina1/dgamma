module DGamma.L2R26StableFront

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
import DGamma.L2R7PlacedCoverage
import DGamma.L2R8OriginMembership
import DGamma.L2R8NativeWords
import DGamma.L2R23SelectedPhase
import DGamma.L2R10PhaseScan
import DGamma.L2R14PhaseRelease
import DGamma.L2R20RetireScans
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22GroupFront
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupRanks
import DGamma.L2R24CompactFront
import DGamma.L2R25StableSchedule
import DGamma.L2R25StablePhase
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The old accumulator chooses one real member of a nonempty catalog.
||| If every candidate is anchored, the observed result is forced.
export
0 nonemptyAnchoredOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {wholeTrace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (cut : Nat) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value wholeTrace) ->
  (items : List (RootCatalogEntry name key world error value)) ->
  (0 each : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item items) ->
    anchorOf ne ke whole (catalogOrdinal item) = Just cut) ->
  (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item items) ->
  originForced ne ke whole (map pred (lastReleaseCut (map catalogOrdinal items))) = True
nonemptyAnchoredOrigin ne ke cut whole [] each item appears = absurd appears
nonemptyAnchoredOrigin ne ke cut whole (head :: rest) each item appears =
  case phaseMapMember catalogOrdinal (head :: rest) (foldl max (catalogOrdinal head) (map catalogOrdinal rest))
    (foldMaximumMember (map catalogOrdinal (head :: rest)) (map catalogOrdinal rest) (catalogOrdinal head) Here
      (\_, later => There later)) of
    (entry ** (member, at)) => rewrite sym at in rewrite each entry member in Refl

||| If the catalog is uniformly anchored, a real birth makes its latest
||| matching origin forced. Even if earlier names match, the computed
||| maximum is the ordinal of a real catalog member. No distinctness oracle.
export
0 anchorForObservedBirthOrigin : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {wholeTrace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (cut : Nat) ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value wholeTrace) ->
  (0 each : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (scanRootCatalog 0 whole)) ->
    anchorOf ne ke whole (catalogOrdinal item) = Just cut) ->
  (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (scanRootCatalog 0 whole)) ->
  originForced ne ke whole (rootOriginAt ne (catalogRoot item) (catalogOrdinal item) (scanRootCatalog 0 whole)) = True
anchorForObservedBirthOrigin {name} {key} {world} {error} {value} ne ke cut whole each item appears =
  nonemptyAnchoredOrigin ne ke cut whole (filter keep allItems)
    (\entry, member => each entry (phaseFilterMember keep entry allItems member))
    item (filterMemberObserved keep item appears True itemKept Refl)
  where
    0 allItems : List (RootCatalogEntry name key world error value)
    allItems = scanRootCatalog 0 whole
    0 keep : RootCatalogEntry name key world error value -> Bool
    keep candidate = catalogOrdinal candidate <= catalogOrdinal item && isYes (decEq @{ne} (catalogRoot item) (catalogRoot candidate))
    0 natSelf : (n : Nat) -> (n <= n) = True
    natSelf Z = Refl
    natSelf (S n) = natSelf n
    0 eqSelf : (x : name) -> (seen : Dec (x = x)) -> isYes seen = True
    eqSelf x (Yes ok) = Refl
    eqSelf x (No contra) = absurd (contra Refl)
    0 itemKept : keep item = True
    itemKept = rewrite natSelf (catalogOrdinal item) in eqSelf (catalogRoot item) (decEq @{ne} (catalogRoot item) (catalogRoot item))

||| Native front scan over a stable suffix: its Retires are checked child
||| controls and its births are actual members of the anchored whole catalog.
export
0 stableTailFrontBits : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, last, start, end : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {rest : Transitions first last} -> {global : Transitions start end} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  (whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value global) ->
  (cut, ordinal : Nat) -> (seen : Bool) ->
  (0 each : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (scanRootCatalog 0 whole)) ->
    anchorOf ne ke whole (catalogOrdinal item) = Just cut) ->
  (run : StableSchedule ne ke owner eligible base n rest) ->
  (0 contained : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (labelCatalog ordinal (chainWord rest))) ->
    Elem item (scanRootCatalog 0 whole)) -> frontOnCheckedChain ne ke whole ordinal seen rest = (True, True)
stableTailFrontBits whole cut ordinal seen each (StableEnd state) contained = sym (frontReadsCheckedChain _ _ whole ordinal seen (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state))
stableTailFrontBits {name} {key} {world} {error} {value} {ne} {ke} {owner} {first} whole cut ordinal seen each
  (StableWait {rest} edge later) contained =
  trans (sym (frontReadsCheckedChain ne ke whole ordinal seen (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first (delayEdge edge) rest tail)))
    (trans (frontSilentNativeStep ne ke whole ordinal seen (delayEdge edge) tail internal)
      (trans (frontReadsCheckedChain ne ke whole (S ordinal) (seen || False) tail)
        (stableTailFrontBits whole cut (S ordinal) (seen || False) each later contained)))
  where
    0 tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest
    tail = observedGroupTrail (observeStableSchedule later)
    0 internal : DGamma.CP5AvailabilityAwarePlacement.rootInputAtSource name key world error value ne (ORetire (childName edge)) first = False
    internal = rewrite childLookup edge in rewrite childOwned edge in Refl
stableTailFrontBits {name} {key} {world} {error} {value} {ne} {ke} {first} whole cut ordinal seen each
  (StableBirth {mid} {rest} root comp checked noRelease foreign separate later) contained =
  trans (sym (frontReadsCheckedChain ne ke whole ordinal seen (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first
      (Fired ne ke (OInsert root Root comp) OInsertTag checked) rest tail)))
    (trans (frontForcedBirthStep ne ke root comp whole ordinal seen checked tail
        (anchorForObservedBirthOrigin ne ke cut whole each (MkRootCatalogEntry ordinal root comp) (contained _ Here)))
      (trans (frontReadsCheckedChain ne ke whole (S ordinal) seen tail)
        (stableTailFrontBits whole cut (S ordinal) seen each later (\item, member => contained item (There member)))))
  where
    0 tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest
    tail = observedGroupTrail (observeStableSchedule later)

||| Derive both historical disposition bits on ANY actual stable cursor.
||| The release history's observed owner means it has no root controls;
||| the suffix does not admit any root control either, after reordering.
export
0 stableReleaseFrontBits : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner, seed : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {rest : Transitions first last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (run : StableSchedule ne ke owner eligible base n rest) ->
  scanFrontDisposition ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run) 0 False
    (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run) = (True, True)
stableReleaseFrontBits {name} {key} {world} {error} {value} {ne} {ke} {seed} {owner} {seedComp} {boundary} {first} {history} {rest}
  base ready seedCheck run = frontAcrossOwnedPrefix ne ke owner whole 0 False base seeded (releasePrefixOwned ready) finish
  where
    0 offset : Nat
    offset = transitionCount history + 0
    0 tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest
    tail = observedGroupTrail (observeStableSchedule run)
    0 seeded : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (MoreTransitions (Fired {before = boundary} {afterState = first} ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) rest)
    seeded = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep boundary (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) rest tail
    0 whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions history (MoreTransitions (Fired {before = boundary} {afterState = first} ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) rest))
    whole = wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run
    0 each : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (scanRootCatalog 0 whole)) ->
      anchorOf ne ke whole (catalogOrdinal item) = Just (S (soleReleaseSlot ready))
    each item appears = nativeGroupCommonAnchor {ne} {ke} {seed} {owner} {seedComp} base ready seedCheck (observeStableSchedule run) item appears
    0 seedEntry : RootCatalogEntry name key world error value
    seedEntry = MkRootCatalogEntry offset seed seedComp
    0 catalog : scanRootCatalog 0 whole = seedEntry :: scanRootCatalog (S offset) tail
    catalog = fst (orderedWholeScans {nameEq = ne} {keyEq = ke} {seed} {owner} {firstComp = seedComp}
      base ready seedCheck (observeStableSchedule run) seedComp 0)
    0 labels : scanRootCatalog (S offset) tail = labelCatalog (S offset) (chainWord rest)
    labels = trans (catalogFromNativeLabels (S offset) tail) (cong (labelCatalog (S offset)) (trailChainWord tail))
    0 contained : (item : RootCatalogEntry name key world error value) -> (0 appears : Elem item (labelCatalog (S offset) (chainWord rest))) ->
      Elem item (scanRootCatalog 0 whole)
    contained item appears = replace {p = Elem item} (sym catalog) (There (replace {p = Elem item} (sym labels) appears))
    0 finish : (seen : Bool) -> scanFrontDisposition ne ke whole offset seen seeded = (True, True)
    finish seen = trans (frontForcedBirthStep ne ke seed seedComp whole offset seen seedCheck tail
      (anchorForObservedBirthOrigin ne ke (S (soleReleaseSlot ready)) whole each seedEntry (replace {p = Elem seedEntry} (sym catalog) Here)))
      (trans (frontReadsCheckedChain ne ke whole (S offset) seen tail)
        (stableTailFrontBits whole (S (soleReleaseSlot ready)) (S offset) seen each run contained))
