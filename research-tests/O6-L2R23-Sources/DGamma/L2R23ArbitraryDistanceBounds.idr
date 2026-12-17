module DGamma.L2R23ArbitraryDistanceBounds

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
import DGamma.L2R23GroupRanks
import Data.Bool
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| For an arbitrarily large native same-anchor group, the original target
||| is exactly cut + physical catalog rank, and is never after the actual
||| birth. Neither equality nor the physical lower bound is assumed.
export
0 nativeSameAnchorTargetBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, owner : name} -> {seedComp : Component key value world error} ->
  {initial, boundary, first, last : SystemState name key value world error} ->
  {pre : Transitions initial boundary} -> {post : Transitions first last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (run : ObservedGroupTail name key world error value ne ke base post) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck run))) ->
  (targetPosition ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck run)
      (catalogOrdinal entry) = S (soleReleaseSlot ready) + length (earlierInCatalog member),
   LTE (S (soleReleaseSlot ready) + length (earlierInCatalog member)) (catalogOrdinal entry))
nativeSameAnchorTargetBound {name} {key} {world} {error} {value} {ne} {ke} {seed} {owner} {seedComp} {pre} {post}
  base ready seedCheck run entry member =
  (targetAtNativeRank ne ke cut whole allAnchored entry member, rankPhysicalFloor (replace {p = SlotOrder cut} (sym catalog) ord) member)
  where
    0 cut : Nat
    cut = S (soleReleaseSlot ready)
    0 whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions pre (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) post))
    whole = orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck run
    0 firstEntry : RootCatalogEntry name key world error value
    firstEntry = MkRootCatalogEntry (transitionCount pre + 0) seed seedComp
    0 laterEntries : List (RootCatalogEntry name key world error value)
    laterEntries = scanRootCatalog (S (catalogOrdinal firstEntry)) (observedGroupTrail run)
    0 catalog : scanRootCatalog 0 whole = firstEntry :: laterEntries
    catalog = fst (orderedWholeScans base ready seedCheck run seedComp cut)
    0 ord : SlotOrder cut (firstEntry :: laterEntries)
    ord = SlotBirth (replace {p = \earlier => LTE earlier (catalogOrdinal firstEntry)} (releaseCompletesPrefix ready) (lteAddRight (transitionCount pre)))
      (nativeSlotOrder (S (catalogOrdinal firstEntry)) (observedGroupTrail run))
    0 allAnchored : (r : RootCatalogEntry name key world error value) -> (0 appears : Elem r (scanRootCatalog 0 whole)) ->
      anchorOf ne ke whole (catalogOrdinal r) = Just cut
    allAnchored r appears = nativeGroupCommonAnchor {ne} {ke} {seed} {owner} {seedComp} base ready seedCheck run r appears

||| Bound the original accumulated scalar by the sum of absolute native
||| birth positions, without charging gaps after the final birth or a ghost
||| entry. This bound uses the whole compiled catalog, even outside the
||| same-anchor domain; the exact same-anchor target is the preceding lemma.
export
0 compiledDistanceSumBound : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  LTE (totalDistance ne ke trail) (sum (map catalogOrdinal (scanRootCatalog 0 trail)))
compiledDistanceSumBound {name} {key} {world} {error} {value} ne ke trail = walk 0 0 (scanRootCatalog 0 trail) reflexive
  where
    0 minusBound : (n, m : Nat) -> LTE (minus n m) n
    minusBound Z Z = reflexive
    minusBound Z (S m) = reflexive
    minusBound (S n) Z = reflexive
    minusBound (S n) (S m) = lteSuccRight (minusBound n m)
    0 coordinateBound : (n : Nat) -> (anchor : Maybe Nat) -> (0 observed : anchorOf ne ke trail n = anchor) ->
      LTE (rootDistance ne ke trail n) n
    coordinateBound n Nothing observed = rewrite observed in LTEZero
    coordinateBound n (Just a) observed = rewrite observed in minusBound n (targetPosition ne ke trail n)
    0 plusBoth : (a,b,c,d : Nat) -> (0 le1 : LTE a b) -> (0 le2 : LTE c d) -> LTE (a+c) (b+d)
    plusBoth Z b c d first second = transitive second (replace {p = LTE d} (plusCommutative d b) (lteAddRight d))
    plusBoth (S a) Z c d first second = absurd first
    plusBoth (S a) (S b) c d (LTESucc first) second = LTESucc (plusBoth a b c d first second)
    0 walk : (lhs, rhs : Nat) -> (entries : List (RootCatalogEntry name key world error value)) -> (0 ordered : LTE lhs rhs) ->
      LTE (foldl (+) lhs (map (\e => rootDistance ne ke trail (catalogOrdinal e)) entries))
        (foldl (+) rhs (map catalogOrdinal entries))
    walk lhs rhs [] ordered = ordered
    walk lhs rhs (e :: rest) ordered = walk (lhs + rootDistance ne ke trail (catalogOrdinal e)) (rhs + catalogOrdinal e) rest
      (plusBoth lhs rhs (rootDistance ne ke trail (catalogOrdinal e)) (catalogOrdinal e) ordered
        (coordinateBound (catalogOrdinal e) (anchorOf ne ke trail (catalogOrdinal e)) Refl))
