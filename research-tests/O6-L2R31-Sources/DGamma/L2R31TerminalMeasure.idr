module DGamma.L2R31TerminalMeasure

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R8NativeWords
import DGamma.L2R21Episode
import DGamma.L2R22GroupMeasure
import DGamma.L2R23GroupRanks
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31CausalAnchor
import DGamma.L2R31TerminalCatalog
import DGamma.L2R31EpisodeScan
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The physical rank in a contiguous root-only route equals its actual
||| catalog position, not merely a lower bound or an assumed target rank.
export
0 rootSpecPhysicalRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  (start : Nat) -> (roots : List (name, Component key value world error)) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (rootSpecCatalog start roots)) ->
  catalogOrdinal entry = start + length (earlierInCatalog member)
rootSpecPhysicalRank start [] entry member = absurd member
rootSpecPhysicalRank start ((root, comp) :: tail) _ Here = sym (plusZeroRightNeutral start)
rootSpecPhysicalRank start ((root, comp) :: tail) entry (There later) =
  trans (rootSpecPhysicalRank (S start) tail entry later) (plusSuccRightSucc start (length (earlierInCatalog later)))

||| The consecutive specification inherits strict physical order before
||| it is used to calculate the target rank in the actual scan.
export
0 rootSpecSlotOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  (start : Nat) -> (roots : List (name, Component key value world error)) -> SlotOrder start (rootSpecCatalog start roots)
rootSpecSlotOrder start [] = SlotEnd
rootSpecSlotOrder start ((root, comp) :: tail) = SlotBirth reflexive (rootSpecSlotOrder (S start) tail)

||| All earlier different-anchor births are exactly the authentic prefix;
||| same-anchor earlier births come only from the actual suffix.
export
0 terminalRankFilters : {item : Type} -> (pos : item -> Nat) -> (anchor : Nat -> Maybe Nat) ->
  (prior, suffix : List item) -> (cut, chosen : Nat) -> (0 chosenCut : anchor chosen = Just cut) ->
  (0 before : (x : item) -> (0 member : Elem x prior) -> (pos x < chosen) = True) ->
  (0 different : (x : item) -> (0 member : Elem x prior) -> (anchor (pos x) == Just cut) = False) ->
  (0 each : (x : item) -> (0 member : Elem x suffix) -> anchor (pos x) = Just cut) ->
  (filter (\e => pos e < chosen && anchor (pos e) == anchor chosen) (prior ++ suffix) = filter (\e => pos e < chosen) suffix,
   filter (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) (prior ++ suffix) = prior)
terminalRankFilters {item} pos anchor prior suffix cut chosen chosenCut before different each =
  case sharedCutFilters pos anchor suffix cut chosen chosenCut each of
    (sameTail, differentTail) =>
      (trans (filterAppend (\e => pos e < chosen && anchor (pos e) == anchor chosen) prior suffix) (trans (cong2 (++) none sameTail) Refl),
       trans (filterAppend (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) prior suffix) (trans (cong2 (++) allPrior differentTail) (appendNilRightNeutral prior)))
  where
    0 none : filter (\e => pos e < chosen && anchor (pos e) == anchor chosen) prior = []
    none = trans (cong (filter (\e => pos e < chosen && anchor (pos e) == anchor chosen)) (sym (appendNilRightNeutral prior)))
      (filterOrderedSplit (\e => pos e < chosen && anchor (pos e) == anchor chosen) prior [] (\e, member => rewrite before e member in rewrite chosenCut in different e member)
        (\e, absent => absurd absent))
    0 allPrior : filter (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) prior = prior
    allPrior = filterOrderedSplit (\e => pos e < chosen && not (anchor (pos e) == anchor chosen)) [] prior (\e, absent => absurd absent)
      (\e, member => rewrite before e member in rewrite chosenCut in rewrite different e member in Refl)

||| The physical end of the earlier prefix dominates even its latest root
||| birth's successor. Retain the real different-anchor contribution.
export
0 prefixOrdinalMaximum : {name, key, world, error : Type} -> {value : key -> Type} ->
  (cap : Nat) -> (prior : List (RootCatalogEntry name key world error value)) ->
  (0 early : (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry prior) -> LT (catalogOrdinal entry) cap) ->
  LTE (fromMaybe 0 (lastReleaseCut (map catalogOrdinal prior))) cap
prefixOrdinalMaximum {name} {key} {world} {error} {value} cap prior early =
  observe (lastReleaseCut (map catalogOrdinal prior)) Refl
  where
    0 mapped : (items : List (RootCatalogEntry name key world error value)) ->
      (0 before : (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry items) -> LT (catalogOrdinal entry) cap) ->
      (n : Nat) -> (0 hit : Elem n (map catalogOrdinal items)) -> LT n cap
    mapped [] before n hit = absurd hit
    mapped (e :: es) before _ Here = before e Here
    mapped (_ :: es) before n (There hit) = mapped es (\e, mem => before e (There mem)) n hit
    0 observe : (seen : Maybe Nat) -> (0 exact : lastReleaseCut (map catalogOrdinal prior) = seen) -> LTE (fromMaybe 0 seen) cap
    observe Nothing exact = LTEZero
    observe (Just n) exact = boundedExclusiveMaximum cap (map catalogOrdinal prior) (mapped prior early) n exact

||| Consume the actual Prelude max, including the tie case.
export
0 maxKeepsLargerLeft : (left, right : Nat) -> (0 under : LTE right left) -> max left right = left
maxKeepsLargerLeft left right under = observe (left > right) Refl
  where
    0 notGreater : (x, y : Nat) -> (0 seen : (x > y) = False) -> LTE x y
    notGreater Z Z seen = LTEZero
    notGreater Z (S y) seen = LTEZero
    notGreater (S x) Z seen = absurd seen
    notGreater (S x) (S y) seen = LTESucc (notGreater x y seen)
    0 observe : (bit : Bool) -> (0 seen : (left > right) = bit) -> max left right = left
    observe True seen = rewrite seen in Refl
    observe False seen = rewrite seen in antisymmetric under (notGreater left right seen)

||| The old targetPosition of each terminal root is exactly that root's
||| physical position. The earlier different-anchor maximum is retained and
||| proved no later than the final release cut, not silently discarded.
export
0 targetOnTerminalRootRoute : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} -> {pre : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (slot : Nat) -> (0 count : transitionCount pre = S slot) ->
  (0 hit : Elem slot (scanReleaseOrdinals ne ke comp 0 (transitionCount pre) base)) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (rootSpecCatalog (transitionCount pre) ((seed, comp) :: roots))) ->
  targetPosition ne ke (appendAvailability base (nativeTrailOfChain (rootRouteTrace route))) (catalogOrdinal entry) = catalogOrdinal entry
targetOnTerminalRootRoute {name} {key} {world} {error} {value} ne ke seed comp {pre} base {roots} route slot count hit entry member =
  case terminalRankFilters catalogOrdinal (anchorOf ne ke whole) (scanRootCatalog 0 base) tailCatalog cut ordinal (sameCut entry member)
    before different sameCut of
    (samePrior, otherPrior) => assemble
      (trans (cong (filter (\e => catalogOrdinal e < ordinal && anchorOf ne ke whole (catalogOrdinal e) == anchorOf ne ke whole ordinal)) catalog)
        (trans samePrior (filterEarlierRanks entry (rootSpecSlotOrder cut ((seed, comp) :: roots)) member)))
      (trans (cong (filter (\e => catalogOrdinal e < ordinal && not (anchorOf ne ke whole (catalogOrdinal e) == anchorOf ne ke whole ordinal))) catalog) otherPrior)
  where
    0 cut : Nat
    cut = transitionCount pre
    0 ordinal : Nat
    ordinal = catalogOrdinal entry
    0 whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions pre (rootRouteTrace route))
    whole = appendAvailability base (nativeTrailOfChain (rootRouteTrace route))
    0 tailCatalog : List (RootCatalogEntry name key world error value)
    tailCatalog = rootSpecCatalog cut ((seed, comp) :: roots)
    0 catalog : scanRootCatalog 0 whole = scanRootCatalog 0 base ++ tailCatalog
    catalog = rootRouteCatalogSplit ne ke comp base route
    0 lower : LTE cut ordinal
    lower = rootSpecAtOrAfter cut ((seed, comp) :: roots) entry member
    0 before : (x : RootCatalogEntry name key world error value) -> (0 present : Elem x (scanRootCatalog 0 base)) ->
      (catalogOrdinal x < ordinal) = True
    before x present = fst (rankComparison (catalogOrdinal x) ordinal) (transitive (catalogBirthBeforeEnd base x present) lower)
    0 different : (x : RootCatalogEntry name key world error value) -> (0 present : Elem x (scanRootCatalog 0 base)) ->
      (anchorOf ne ke whole (catalogOrdinal x) == Just cut) = False
    different x present = earlierOrdinalRejectsAnchor ne ke whole (catalogOrdinal x) cut (catalogBirthBeforeEnd base x present)
    0 sameCut : (x : RootCatalogEntry name key world error value) -> (0 present : Elem x tailCatalog) ->
      anchorOf ne ke whole (catalogOrdinal x) = Just cut
    sameCut x present = trans (inheritedLastCutForRootRoute ne ke seed comp base route slot (catalogOrdinal x) count
      (lteToLeTrue (rootSpecAtOrAfter cut ((seed, comp) :: roots) x present)) hit) (cong Just (sym count))
    0 assemble :
      (0 same : filter (\e => catalogOrdinal e < ordinal && anchorOf ne ke whole (catalogOrdinal e) == anchorOf ne ke whole ordinal)
        (scanRootCatalog 0 whole) = earlierInCatalog member) ->
      (0 other : filter (\e => catalogOrdinal e < ordinal && not (anchorOf ne ke whole (catalogOrdinal e) == anchorOf ne ke whole ordinal))
        (scanRootCatalog 0 whole) = scanRootCatalog 0 base) -> targetPosition ne ke whole ordinal = ordinal
    assemble same other =
      rewrite same in rewrite other in rewrite sameCut entry member in
      rewrite sym (rootSpecPhysicalRank cut ((seed, comp) :: roots) entry member) in
        maxKeepsLargerLeft ordinal (fromMaybe 0 (lastReleaseCut (map catalogOrdinal (scanRootCatalog 0 base))))
          (transitive (prefixOrdinalMaximum cut (scanRootCatalog 0 base) (catalogBirthBeforeEnd base)) lower)

||| Exact target on the scanned episode tape itself, not just a finite
||| enumerator's synthetic route or a lower bound from saturated minus.
export
0 targetOnReleasedEpisode : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (rootSpecCatalog (transitionCount (episodePrefixTrace episode)) ((seed, comp) :: roots))) ->
  targetPosition ne ke (routedEpisodeTrail ne ke owner comp episode route) (catalogOrdinal entry) = catalogOrdinal entry
targetOnReleasedEpisode {name} {key} {world} {error} {value} ne ke owner seed comp episode route entry member =
  trans (cong (\trail => targetPosition ne ke trail (catalogOrdinal entry)) (routedEpisodeTrailEquation ne ke owner comp episode route))
    (targetOnTerminalRootRoute ne ke seed comp (stemTrail stem) route (stemFinalSlot stem) (stemCutExact stem) (stemReleaseHit stem) entry member)
  where
    0 stem : EpisodeNativeStem name key world error value ne ke comp (episodePrefixTrace episode)
    stem = scanReleasedEpisode ne ke owner comp episode

||| Each member of the placed suffix has zero old distance at its real
||| ordinal. This is not a zero result for arbitrary earlier prefix roots.
export
0 releasedEpisodeRootDistanceZero : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (rootSpecCatalog (transitionCount (episodePrefixTrace episode)) ((seed, comp) :: roots))) ->
  rootDistance ne ke (routedEpisodeTrail ne ke owner comp episode route) (catalogOrdinal entry) = 0
releasedEpisodeRootDistanceZero ne ke owner seed comp episode route entry member =
  inspect (anchorOf ne ke (routedEpisodeTrail ne ke owner comp episode route) (catalogOrdinal entry)) Refl
  where
    0 inspect : (seen : Maybe Nat) ->
      (0 exact : anchorOf ne ke (routedEpisodeTrail ne ke owner comp episode route) (catalogOrdinal entry) = seen) ->
      rootDistance ne ke (routedEpisodeTrail ne ke owner comp episode route) (catalogOrdinal entry) = 0
    inspect Nothing exact = rewrite exact in Refl
    inspect (Just _) exact = rewrite exact in
      rewrite targetOnReleasedEpisode ne ke owner seed comp episode route entry member in sym (minusZeroN (catalogOrdinal entry))

||| Measure every member of the actual scanned placement fiber. The result
||| includes the exact target before deriving zero of saturating distance.
export
0 measuredReleasedFiber : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (placedRootsAt ne ke (routedEpisodeTrail ne ke owner comp episode route) (transitionCount (episodePrefixTrace episode)))) ->
  (targetPosition ne ke (routedEpisodeTrail ne ke owner comp episode route) (catalogOrdinal entry) = catalogOrdinal entry,
   rootDistance ne ke (routedEpisodeTrail ne ke owner comp episode route) (catalogOrdinal entry) = 0)
measuredReleasedFiber {name} {key} {world} {error} {value} ne ke owner seed comp episode {roots} route entry member =
  (targetOnReleasedEpisode ne ke owner seed comp episode route entry nativeMember,
   releasedEpisodeRootDistanceZero ne ke owner seed comp episode route entry nativeMember)
  where
    0 nativeMember : Elem entry (rootSpecCatalog (transitionCount (episodePrefixTrace episode)) ((seed, comp) :: roots))
    nativeMember = replace {p = Elem entry} (routedEpisodeFiber ne ke owner seed comp episode route) member
