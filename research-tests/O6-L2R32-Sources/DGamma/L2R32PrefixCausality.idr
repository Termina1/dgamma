module DGamma.L2R32PrefixCausality

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7CatalogBirth
import DGamma.L2R7Classifier
import DGamma.L2R13ForcedAnchor
import DGamma.L2R22GroupMeasure
import DGamma.L2R27ReleaseMaximum
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R22SelectedObservations
import DGamma.L2R23SelectedPhase
import DGamma.L2R26WordBirth
import DGamma.L2R31CausalAnchor
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

import DGamma.L2R7ObservedAny

import DGamma.L2R7PlacedCoverage

import DGamma.L2R14PhaseRelease

import DGamma.L2R3ForcedClosure

%default total
%unbound_implicits off

||| Fixed physical prefix, arbitrary native suffix (including removals
||| and roots). A query through the cut reads only the common native states.
export
0 releaseScanOnNativePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, final : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (bound : Nat) ->
  (past : Transitions first cut) -> (suffix : Transitions cut final) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (0 beforeCut : LTE bound (transitionCount past)) ->
  scanReleaseOrdinals ne ke comp 0 bound full = scanReleaseOrdinals ne ke comp 0 bound base
releaseScanOnNativePrefix ne ke comp bound past suffix base full beforeCut =
  trans (releaseScanFromWindow ne ke comp 0 bound full)
    (trans (releaseWindowOnPre ne ke comp 0 bound past suffix beforeCut)
      (sym (releaseScanFromWindow ne ke comp 0 bound base)))

||| The suffix catalog cannot have an entry before the actual offset.
export
0 rootCatalogAtOrAfterOffset : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (offset : Nat) -> (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) -> (0 present : Elem entry (scanRootCatalog offset trail)) ->
  LTE offset (catalogOrdinal entry)
rootCatalogAtOrAfterOffset offset trail entry present = case scanCatalogBirth offset trail entry present of
  MkCatalogBirthAt occurrence exact => replace {p = LTE offset} (sym exact) (lteAddRight offset)

||| The research scanner's tape is indexed by the entire actual chain.
||| Every constructor is determined by the indexed native head and tail.
||| This is structural reification, not extensional state/proof equality.
export
0 nativeResearchTapeExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  trail = nativeTrailOfChain run
nativeResearchTapeExact (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) = Refl
nativeResearchTapeExact (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep state edge tail later) =
  cong (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep state edge tail) (nativeResearchTapeExact later)

||| Extension appends exactly the suffix catalog with the native offset.
export
0 catalogOnNativeAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, final : SystemState name key value world error} -> {past : Transitions first cut} -> {suffix : Transitions cut final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  scanRootCatalog 0 full = scanRootCatalog 0 base ++ scanRootCatalog (transitionCount past) tail
catalogOnNativeAppend {past} ne ke comp base tail full =
  trans (cong (scanRootCatalog 0) (trans (nativeResearchTapeExact full) (sym (nativeResearchTapeExact (appendAvailability base tail)))))
    (trans (fst (retireNativeScanAppend ne ke comp 0 0 base tail))
      (cong (\off => scanRootCatalog 0 base ++ scanRootCatalog off tail) (plusZeroRightNeutral (transitionCount past))))

||| Earlier eligible entries are EXACTLY the same ordered list when the
||| tape is extended beyond the query. A suffix root can never be eligible.
export
0 prefixEligibleCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, final : SystemState name key value world error} -> {past : Transitions first cut} -> {suffix : Transitions cut final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (query : Nat) -> (0 early : LT query (transitionCount past)) ->
  filter (\e => catalogOrdinal e <= query) (scanRootCatalog 0 full) =
    filter (\e => catalogOrdinal e <= query) (scanRootCatalog 0 base)
prefixEligibleCatalog {name} {key} {world} {error} {value} {past} ne ke comp base tail full query early =
  trans (cong (filter (\e => catalogOrdinal e <= query)) (catalogOnNativeAppend ne ke comp base tail full))
    (trans (filterAppend (\e => catalogOrdinal e <= query) (scanRootCatalog 0 base) (scanRootCatalog (transitionCount past) tail))
      (trans (cong (filter (\e => catalogOrdinal e <= query) (scanRootCatalog 0 base) ++) (discard (scanRootCatalog (transitionCount past) tail) reject))
        (appendNilRightNeutral (filter (\e => catalogOrdinal e <= query) (scanRootCatalog 0 base)))))
  where
    0 reject : (e : RootCatalogEntry name key world error value) -> (0 present : Elem e (scanRootCatalog (transitionCount past) tail)) ->
      (catalogOrdinal e <= query) = False
    reject e present = seen (catalogOrdinal e <= query) Refl
      where
        0 seen : (bit : Bool) -> (0 test : (catalogOrdinal e <= query) = bit) -> bit = False
        seen False test = Refl
        seen True test = void (succNotLTEpred (transitive (transitive early (rootCatalogAtOrAfterOffset (transitionCount past) tail e present))
          (lteReflectsLTE (catalogOrdinal e) query (trans (sym (leToLte (catalogOrdinal e) query)) test))))
    0 discard : (entries : List (RootCatalogEntry name key world error value)) ->
      (0 each : (e : RootCatalogEntry name key world error value) -> (0 present : Elem e entries) -> (catalogOrdinal e <= query) = False) ->
      filter (\e => catalogOrdinal e <= query) entries = []
    discard [] each = Refl
    discard (x :: xs) each = trans (filterObservedHead (\e => catalogOrdinal e <= query) x xs False (each x Here))
      (discard xs (\e, member => each e (There member)))

||| Pointwise equality on an actual finite inventory lifts to its fold.
export
0 concatMapOnMembers : {item, output : Type} -> (old, new : item -> List output) -> (items : List item) ->
  (0 each : (entry : item) -> (0 present : Elem entry items) -> old entry = new entry) ->
  concatMap old items = concatMap new items
concatMapOnMembers {item} {output} old new items each = collect [] items each
  where
    0 collect : (start : List output) -> (todo : List item) ->
      (0 agree : (entry : item) -> (0 found : Elem entry todo) -> old entry = new entry) ->
      foldl (\acc, entry => acc ++ old entry) start todo = foldl (\acc, entry => acc ++ new entry) start todo
    collect start [] agree = Refl
    collect start (e :: es) agree = trans
      (cong (\acc => foldl (\before, entry => before ++ old entry) acc es) (cong (start ++) (agree e Here)))
      (collect (start ++ new e) es (\later, found => agree later (There found)))

||| The complete ordered release input to the maximum is invariant before
||| the common cut. Even a forced root keeps the same authentic anchor.
export
0 nativePrefixAnchor : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, final : SystemState name key value world error} -> {past : Transitions first cut} -> {suffix : Transitions cut final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (query : Nat) -> (0 early : LT query (transitionCount past)) -> anchorOf ne ke full query = anchorOf ne ke base query
nativePrefixAnchor {name} {key} {world} {error} {value} {past} {suffix} ne ke comp base tail full query early =
  cong lastReleaseCut (trans
    (cong (concatMap (\e => scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) full))
      (prefixEligibleCatalog ne ke comp base tail full query early))
    (concatMapOnMembers (\e => scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) full)
      (\e => scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) base)
      (filter (\e => catalogOrdinal e <= query) (scanRootCatalog 0 base)) transport))
  where
    0 transport : (entry : RootCatalogEntry name key world error value) ->
      (0 present : Elem entry (filter (\e => catalogOrdinal e <= query) (scanRootCatalog 0 base))) ->
      scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) full =
      scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) base
    transport entry present = releaseScanOnNativePrefix ne ke (catalogComponent entry) (catalogOrdinal entry) past suffix base full
      (transitive (lteReflectsLTE (catalogOrdinal entry) query
        (trans (sym (leToLte (catalogOrdinal entry) query))
          (witnessedFilterTest (\e => catalogOrdinal e <= query) (scanRootCatalog 0 base) entry present))) (lteSuccLeft early))

||| An ordered eligibility filter cannot remove a successful key seed.
export
0 anyThroughFilter : {item : Type} -> (test, keep : item -> Bool) -> (items : List item) ->
  (0 whenever : (e : item) -> test e = True -> keep e = True) -> any test items = any test (filter keep items)
anyThroughFilter test keep [] whenever = Refl
anyThroughFilter test keep (first :: rest) whenever = check (test first) (keep first) Refl Refl
  where
    0 check : (hit, retain : Bool) -> (0 tested : test first = hit) -> (0 retained : keep first = retain) ->
      any test (first :: rest) = any test (filter keep (first :: rest))
    check False False tested retained = rewrite tested in rewrite retained in anyThroughFilter test keep rest whenever
    check False True tested retained = rewrite retained in rewrite tested in anyThroughFilter test keep rest whenever
    check True True tested retained = rewrite retained in rewrite tested in
      trans (anyFoldTrue test rest) (sym (anyFoldTrue test (filter keep rest)))
    check True False tested retained = void (absurd (trans (sym retained) (whenever first tested)))

||| Preserve the authentic key seed test (both positive and negative) for
||| every query before the common cut. Later contributions are ineligible.
export
0 nativePrefixKeyForce : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, final : SystemState name key value world error} -> {past : Transitions first cut} -> {suffix : Transitions cut final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (query : Nat) -> (0 early : LT query (transitionCount past)) -> keyForcedOrdinal ne ke full query = keyForcedOrdinal ne ke base query
nativePrefixKeyForce {name} {key} {world} {error} {value} {past} {suffix} ne ke comp base tail full query early =
  trans (anyThroughFilter inFull eligible (scanRootCatalog 0 full) (eligibleOnHit full))
    (trans (cong (any inFull) (prefixEligibleCatalog ne ke comp base tail full query early))
      (trans (foldAny (filter eligible (scanRootCatalog 0 base)) element)
        (sym (anyThroughFilter inBase eligible (scanRootCatalog 0 base) (eligibleOnHit base)))))
  where
    eligible : RootCatalogEntry name key world error value -> Bool
    eligible e = catalogOrdinal e <= query
    reads : {a, b : SystemState name key value world error} -> {word : Transitions a b} ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value word -> RootCatalogEntry name key world error value -> Bool
    reads tape e = catalogOrdinal e == query && not (null (scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) tape))
    inFull : RootCatalogEntry name key world error value -> Bool
    inFull = reads full
    inBase : RootCatalogEntry name key world error value -> Bool
    inBase = reads base
    0 eligibleOnHit : {a, b : SystemState name key value world error} -> {word : Transitions a b} ->
      (tape : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value word) ->
      (entry : RootCatalogEntry name key world error value) -> reads tape entry = True -> eligible entry = True
    eligibleOnHit tape entry hit = lteToLeTrue (replace {p = \n => LTE n query} (sym (phaseNatEqual (catalogOrdinal entry) query
      (fst (acceptedConjunction (catalogOrdinal entry == query)
        (not (null (scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) tape))) hit)))) reflexive)
    0 element : (entry : RootCatalogEntry name key world error value) ->
      (0 found : Elem entry (filter eligible (scanRootCatalog 0 base))) -> inFull entry = inBase entry
    element entry found = cong (\hits => catalogOrdinal entry == query && not (null hits))
      (releaseScanOnNativePrefix ne ke (catalogComponent entry) (catalogOrdinal entry) past suffix base full
        (transitive (lteReflectsLTE (catalogOrdinal entry) query (trans (sym (leToLte (catalogOrdinal entry) query))
          (witnessedFilterTest eligible (scanRootCatalog 0 base) entry found))) (lteSuccLeft early)))
    0 foldAny : (items : List (RootCatalogEntry name key world error value)) ->
      (0 same : (entry : RootCatalogEntry name key world error value) -> (0 found : Elem entry items) -> inFull entry = inBase entry) ->
      any inFull items = any inBase items
    foldAny items same = scan False items same
      where
        0 scan : (start : Bool) -> (xs : List (RootCatalogEntry name key world error value)) ->
          (0 agree : (entry : RootCatalogEntry name key world error value) -> (0 found : Elem entry xs) -> inFull entry = inBase entry) ->
          foldl (\acc, entry => acc || inFull entry) start xs = foldl (\acc, entry => acc || inBase entry) start xs
        scan start [] agree = Refl
        scan start (entry :: xs) agree = rewrite agree entry Here in
          scan (start || inBase entry) xs (\each, found => agree each (There found))

||| A root's own ordinal is always retained by its <= ordinal filter.
export
0 ordinalInEligibleCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  (query : Nat) -> (entries : List (RootCatalogEntry name key world error value)) ->
  (Elem query (map catalogOrdinal entries) -> Elem query (map catalogOrdinal (filter (\e => catalogOrdinal e <= query) entries)),
   Elem query (map catalogOrdinal (filter (\e => catalogOrdinal e <= query) entries)) -> Elem query (map catalogOrdinal entries))
ordinalInEligibleCatalog {name} {key} {world} {error} {value} query entries = (include, forget)
  where
    0 include : Elem query (map catalogOrdinal entries) -> Elem query (map catalogOrdinal (filter (\e => catalogOrdinal e <= query) entries))
    include member = case phaseMapMember catalogOrdinal entries query member of
      (entry ** (found, equal)) => replace {p = \n => Elem n (map catalogOrdinal (filter (\e => catalogOrdinal e <= query) entries))} equal
        (elemMap catalogOrdinal (filterMemberObserved (\e => catalogOrdinal e <= query) entry found True
          (lteToLeTrue (replace {p = \n => LTE n query} (sym equal) reflexive)) Refl))
    0 forget : Elem query (map catalogOrdinal (filter (\e => catalogOrdinal e <= query) entries)) -> Elem query (map catalogOrdinal entries)
    forget member = case phaseMapMember catalogOrdinal (filter (\e => catalogOrdinal e <= query) entries) query member of
      (entry ** (found, equal)) => replace {p = \n => Elem n (map catalogOrdinal entries)} equal
        (elemMap catalogOrdinal (phaseFilterMember (\e => catalogOrdinal e <= query) entry entries found))

||| Membership at a physical ordinal is transported by exact eligible
||| catalog equality; this preserves repeated labels at distinct cuts.
export
0 prefixRootOrdinalByCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  (query : Nat) -> (left, right : List (RootCatalogEntry name key world error value)) ->
  (0 same : filter (\e => catalogOrdinal e <= query) left = filter (\e => catalogOrdinal e <= query) right) ->
  (Elem query (map catalogOrdinal left) -> Elem query (map catalogOrdinal right),
   Elem query (map catalogOrdinal right) -> Elem query (map catalogOrdinal left))
prefixRootOrdinalByCatalog query left right same =
  (\here => snd (ordinalInEligibleCatalog query right) (shift same (fst (ordinalInEligibleCatalog query left) here)),
   \here => snd (ordinalInEligibleCatalog query left) (shift (sym same) (fst (ordinalInEligibleCatalog query right) here)))
  where
    0 shift : {a, b : List (RootCatalogEntry name key world error value)} -> (0 eq : a = b) ->
      Elem query (map catalogOrdinal a) -> Elem query (map catalogOrdinal b)
    shift Refl here = here

||| Ordered forcing is invariant for an earlier root. Both transports
||| recurse through the least closure, not just the executable classifier.
export
0 nativePrefixForceAgreement : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, final : SystemState name key value world error} -> {past : Transitions first cut} -> {suffix : Transitions cut final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (tail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value suffix) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions past suffix)) ->
  (query : Nat) -> (0 early : LT query (transitionCount past)) ->
  (ForcedOnTrace ne ke full query -> ForcedOnTrace ne ke base query,
   ForcedOnTrace ne ke base query -> ForcedOnTrace ne ke full query)
nativePrefixForceAgreement {past} ne ke comp base tail full query early = (\f => restrict query f early, \f => extendForce query f early)
  where
    0 rootAt : (n : Nat) -> (0 under : LT n (transitionCount past)) ->
      (Elem n (map catalogOrdinal (scanRootCatalog 0 full)) -> Elem n (map catalogOrdinal (scanRootCatalog 0 base)),
       Elem n (map catalogOrdinal (scanRootCatalog 0 base)) -> Elem n (map catalogOrdinal (scanRootCatalog 0 full)))
    rootAt n under = prefixRootOrdinalByCatalog n (scanRootCatalog 0 full) (scanRootCatalog 0 base)
      (prefixEligibleCatalog ne ke comp base tail full n under)
    0 restrict : (n : Nat) -> (0 f : ForcedOnTrace ne ke full n) -> (0 under : LT n (transitionCount past)) -> ForcedOnTrace ne ke base n
    restrict n (DGamma.L2R3ForcedClosure.KeyForces root seeded) under = DGamma.L2R3ForcedClosure.KeyForces
      (fst (rootAt n under) root) (trans (sym (nativePrefixKeyForce ne ke comp base tail full n under)) seeded)
    restrict n (DGamma.L2R3ForcedClosure.OrderForces {earlier} previous root ordered) under = DGamma.L2R3ForcedClosure.OrderForces
      (restrict earlier previous (transitive ordered (lteSuccLeft under))) (fst (rootAt n under) root) ordered
    0 extendForce : (n : Nat) -> (0 f : ForcedOnTrace ne ke base n) -> (0 under : LT n (transitionCount past)) -> ForcedOnTrace ne ke full n
    extendForce n (DGamma.L2R3ForcedClosure.KeyForces root seeded) under = DGamma.L2R3ForcedClosure.KeyForces
      (snd (rootAt n under) root) (trans (nativePrefixKeyForce ne ke comp base tail full n under) seeded)
    extendForce n (DGamma.L2R3ForcedClosure.OrderForces {earlier} previous root ordered) under = DGamma.L2R3ForcedClosure.OrderForces
      (extendForce earlier previous (transitive ordered (lteSuccLeft under))) (snd (rootAt n under) root) ordered
