module DGamma.L2R23TwoDelayMeasure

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
import DGamma.L2R6Iteration
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22GroupMeasure
import DGamma.L2R22SelectedObservations
import DGamma.L2R23GroupRanks
import DGamma.L2R23TwoDelay
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native absolute ordinals compose across the actual checked chain, not
||| a separately evaluated trail reifier. The left length is physical.
export
0 chainCatalogAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} -> (offset : Nat) ->
  (front : Transitions first cut) -> (tail : Transitions cut last) ->
  checkedChainCatalog offset (appendTransitions front tail) =
    checkedChainCatalog offset front ++ checkedChainCatalog (transitionCount front + offset) tail
chainCatalogAppend offset NoTransitions tail = Refl
chainCatalogAppend {name} {key} {world} {error} {value}
  offset (MoreTransitions (Fired ne ke a tag check) rest) tail =
  trans (cong (rootCatalogStep offset a) (chainCatalogAppend (S offset) rest tail))
    (trans (rootAppend a (checkedChainCatalog (S offset) rest) (checkedChainCatalog (transitionCount rest + S offset) tail))
      (cong (\start => rootCatalogStep offset a (checkedChainCatalog (S offset) rest) ++ checkedChainCatalog start tail)
        (sym (plusSuccRightSucc (transitionCount rest) offset))))
  where
    0 rootAppend : (action : Action name key value world error) ->
      (left, right : List (RootCatalogEntry name key world error value)) ->
      rootCatalogStep offset action (left ++ right) = rootCatalogStep offset action left ++ right
    rootAppend (OInsert who Root comp) left right = Refl
    rootAppend (OInsert who (ChildOf parent) comp) left right = Refl
    rootAppend (ORetire who) left right = Refl
    rootAppend (ORemove who) left right = Refl
    rootAppend (LBegin who) left right = Refl
    rootAppend (LAdvance who) left right = Refl
    rootAppend (LDivert who) left right = Refl
    rootAppend (LUnload who) left right = Refl
    rootAppend (LLeave who) left right = Refl

||| A native retirement gap consumes physical slots but contributes no
||| root identity to the compiled catalog.
export
0 chainRetireGap : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {n : Nat} ->
  {first, cut : SystemState name key value world error} -> {trace : Transitions first cut} ->
  (comp : Component key value world error) -> (offset : Nat) -> (run : RetireSpine ne ke root owner n trace) ->
  (transitionCount trace = n, checkedChainCatalog offset trace = [])
chainRetireGap {ne} {ke} comp offset run =
  case retireSpineScans ne ke comp offset 0 run of
    (count, catalog, _) => (count, trans (sym (catalogFromExactChain offset (retireSpineTrail run))) catalog)

||| Positional rule for a native delayed birth, with the original component
||| and the live native continuation. Only the exact checked gap can supply n.
export
0 chainGapThenRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} -> {n : Nat} ->
  {first, cut, born, last : SystemState name key value world error} -> {gapTrace : Transitions first cut} ->
  (comp : Component key value world error) -> (offset : Nat) -> (gap : RetireSpine ne ke root owner n gapTrace) ->
  (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) cut = Just (OInsertTag, born)) ->
  (rest : Transitions born last) ->
  checkedChainCatalog offset (appendTransitions gapTrace (MoreTransitions
    (Fired ne ke (OInsert root Root comp) OInsertTag checked) rest)) =
  MkRootCatalogEntry (n + offset) root comp :: checkedChainCatalog (S (n + offset)) rest
chainGapThenRoot {ne} {ke} {root} {gapTrace} comp offset gap checked rest =
  case chainRetireGap comp offset gap of
    (count, empty) => trans (chainCatalogAppend offset gapTrace (MoreTransitions
      (Fired ne ke (OInsert root Root comp) OInsertTag checked) rest))
      (rewrite empty in rewrite count in Refl)

||| Physical catalog of the native two-delay cursor: third absolute slot
||| includes both preceding gaps. Each trailing Retire is still in the
||| checked chain but contributes no catalog element.
export
0 twoDelayCatalog : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, second, third, owner : name} ->
  {seedComp, secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {initial, boundary, first : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []) ->
  (0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []) ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  scanRootCatalog 0 (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck
    (twoRunObservation base skipSecond skipThird run)) =
  [MkRootCatalogEntry (S (soleReleaseSlot ready)) seed seedComp,
   MkRootCatalogEntry (p + S (S (soleReleaseSlot ready))) second secondComp,
   MkRootCatalogEntry (q + S (p + S (S (soleReleaseSlot ready)))) third thirdComp]
twoDelayCatalog {name} {key} {world} {error} {value} {ne} {ke} {seed} {second} {third} {owner}
  {seedComp} {secondComp} {thirdComp} {p} {q} {r} {boundary} {first} {history} base ready seedCheck skipSecond skipThird run =
  trans (catalogFromExactChain 0 (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck
    (twoRunObservation base skipSecond skipThird run)))
    (trans (chainCatalogAppend 0 history (MoreTransitions seedEdge (twoRunTrace run)))
      (trans (cong (\c => c ++ checkedChainCatalog (transitionCount history + 0) (MoreTransitions seedEdge (twoRunTrace run)))
        (trans (sym (catalogFromExactChain 0 base)) (releasePrefixCatalog ready)))
        (trans (cong (\x => checkedChainCatalog x (MoreTransitions seedEdge (twoRunTrace run)))
          (trans (plusZeroRightNeutral (transitionCount history)) (releaseCompletesPrefix ready)))
          (cong (MkRootCatalogEntry (S (soleReleaseSlot ready)) seed seedComp ::) laterExact))))
  where
    0 seedEdge : Transition boundary first
    seedEdge = Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck
    0 laterStart : Nat
    laterStart = S (S (soleReleaseSlot ready))
    0 secondSlot : Nat
    secondSlot = p + laterStart
    0 thirdSlot : Nat
    thirdSlot = q + S secondSlot
    0 thirdTail : Transitions (afterSecond run) (runEnd run)
    thirdTail = appendTransitions (beforeThirdTrace run) (MoreTransitions
      (Fired ne ke (OInsert third Root thirdComp) OInsertTag (thirdCheck run)) (afterThirdTrace run))
    0 laterExact : checkedChainCatalog laterStart (twoRunTrace run) =
      [MkRootCatalogEntry secondSlot second secondComp, MkRootCatalogEntry thirdSlot third thirdComp]
    laterExact = trans (chainGapThenRoot {ne} {ke} {root = second} {owner} secondComp laterStart
      (beforeSecondRun run) (secondCheck run) thirdTail)
      (cong (MkRootCatalogEntry secondSlot second secondComp ::)
        (trans (chainGapThenRoot {ne} {ke} {root = third} {owner} thirdComp (S secondSlot)
          (beforeThirdRun run) (thirdCheck run) (afterThirdTrace run))
          (cong (MkRootCatalogEntry thirdSlot third thirdComp ::)
            (snd (chainRetireGap thirdComp (S thirdSlot) (afterThirdRun run))))))

||| Consume the ordered rank through a compiler-owned explicit catalog
||| observation. No equality of the membership proof before/after transport.
export
0 targetAtObservedRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (cut : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (0 anchors : (entry : RootCatalogEntry name key world error value) -> (0 appears : Elem entry (scanRootCatalog 0 trail)) ->
    anchorOf ne ke trail (catalogOrdinal entry) = Just cut) ->
  (entries : List (RootCatalogEntry name key world error value)) -> (0 catalog : scanRootCatalog 0 trail = entries) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry entries) ->
  targetPosition ne ke trail (catalogOrdinal entry) = cut + length (earlierInCatalog member)
targetAtObservedRank ne ke cut trail anchors entries catalog entry member =
  case sharedCutFilters catalogOrdinal (anchorOf ne ke trail) entries cut (catalogOrdinal entry)
    (anchorHere entry member) anchorHere of
    (sameAnchor, noDifferent) => targetFromObservedRanks ne ke trail (catalogOrdinal entry) cut (earlierInCatalog member)
      (anchorHere entry member)
      (filterOverCatalog (\e => catalogOrdinal e < catalogOrdinal entry && anchorOf ne ke trail (catalogOrdinal e) == anchorOf ne ke trail (catalogOrdinal entry))
        catalog (trans sameAnchor (filterEarlierRanks entry (replace {p = SlotOrder 0} catalog (nativeSlotOrder 0 trail)) member)))
      (filterOverCatalog (\e => catalogOrdinal e < catalogOrdinal entry && not (anchorOf ne ke trail (catalogOrdinal e) == anchorOf ne ke trail (catalogOrdinal entry)))
        catalog noDifferent)
  where
    0 anchorHere : (r : RootCatalogEntry name key world error value) -> (0 appears : Elem r entries) -> anchorOf ne ke trail (catalogOrdinal r) = Just cut
    anchorHere r appears = anchors r (replace {p = Elem r} (sym catalog) appears)

||| A root's displacement is its cumulative native delay, not the width
||| of just the immediate gap. This equality is not based on a guessed sum.
export
0 removeCutKeepDelay : (delay, target : Nat) -> minus (delay + target) target = delay
removeCutKeepDelay delay Z = trans (minusZeroRight (delay + Z)) (plusZeroRightNeutral delay)
removeCutKeepDelay delay (S target) = rewrite sym (plusSuccRightSucc delay target) in removeCutKeepDelay delay target

||| Measure the original scalar and the COMPLETE ordered distance vector
||| of a two-delay cursor. The last coordinate is p+q (written q+p), since
||| only the selected root's absolute slot changes under a single swap.
export
0 twoDelayDistances : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, second, third, owner : name} ->
  {seedComp, secondComp, thirdComp : Component key value world error} -> {p, q, r : Nat} ->
  {initial, boundary, first : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (0 skipSecond : (b : Nat) -> scanReleaseOrdinals ne ke secondComp 0 b base = []) ->
  (0 skipThird : (b : Nat) -> scanReleaseOrdinals ne ke thirdComp 0 b base = []) ->
  (run : TwoBirthRun name key world error value ne ke second third owner secondComp thirdComp p q r first) ->
  (map (\entry => rootDistance ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
    base seedCheck (twoRunObservation base skipSecond skipThird run)) (catalogOrdinal entry))
    (scanRootCatalog 0 (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
      base seedCheck (twoRunObservation base skipSecond skipThird run))) = [0, p, q+p],
   totalDistance ne ke (orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp}
      base seedCheck (twoRunObservation base skipSecond skipThird run)) = p + (q + p))
twoDelayDistances {name} {key} {world} {error} {value} {ne} {ke} {seed} {second} {third} {owner}
  {seedComp} {secondComp} {thirdComp} {p} {q} {r} {boundary} {first} {history} base ready seedCheck skipSecond skipThird run =
  (vector, cong sum vector)
  where
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) (twoRunTrace run)))
    actual = orderedWholeTrail {nameEq = ne} {keyEq = ke} {seed} {firstComp = seedComp} base seedCheck
      (twoRunObservation base skipSecond skipThird run)
    0 cut : Nat
    cut = S (soleReleaseSlot ready)
    0 firstEntry : RootCatalogEntry name key world error value
    firstEntry = MkRootCatalogEntry cut seed seedComp
    0 secondEntry : RootCatalogEntry name key world error value
    secondEntry = MkRootCatalogEntry (p + S cut) second secondComp
    0 lastEntry : RootCatalogEntry name key world error value
    lastEntry = MkRootCatalogEntry (q + S (p + S cut)) third thirdComp
    0 actualCatalog : scanRootCatalog 0 actual = [firstEntry, secondEntry, lastEntry]
    actualCatalog = twoDelayCatalog {ne} {ke} {seed} {second} {third} {owner} {seedComp} {secondComp} {thirdComp}
      base ready seedCheck skipSecond skipThird run
    0 eachAnchor : (entry : RootCatalogEntry name key world error value) -> (0 appears : Elem entry (scanRootCatalog 0 actual)) ->
      anchorOf ne ke actual (catalogOrdinal entry) = Just cut
    eachAnchor entry appears = nativeGroupCommonAnchor {ne} {ke} {seed} {owner} {seedComp} base ready seedCheck
      (twoRunObservation base skipSecond skipThird run) entry appears
    0 forEntry : (entry : RootCatalogEntry name key world error value) ->
      (0 member : Elem entry [firstEntry, secondEntry, lastEntry]) ->
      rootDistance ne ke actual (catalogOrdinal entry) = minus (catalogOrdinal entry) (cut + length (earlierInCatalog member))
    forEntry entry member = distanceFromAssignedTarget ne ke actual (catalogOrdinal entry) cut (cut + length (earlierInCatalog member))
      (eachAnchor entry (replace {p = Elem entry} (sym actualCatalog) member))
      (targetAtObservedRank ne ke cut actual eachAnchor [firstEntry, secondEntry, lastEntry] actualCatalog entry member)
    0 firstDistance : rootDistance ne ke actual cut = 0
    firstDistance = trans (forEntry firstEntry Here) (trans (cong (minus cut) (plusZeroRightNeutral cut)) (sym (minusZeroN cut)))
    0 nextTarget : cut + 1 = S cut
    nextTarget = trans (sym (plusSuccRightSucc cut Z)) (cong S (plusZeroRightNeutral cut))
    0 nextDistance : rootDistance ne ke actual (p + S cut) = p
    nextDistance = trans (forEntry secondEntry (There Here))
      (trans (cong (minus (p + S cut)) nextTarget) (removeCutKeepDelay p (S cut)))
    0 thirdTarget : cut + 2 = S (S cut)
    thirdTarget = trans (sym (plusSuccRightSucc cut 1)) (cong S nextTarget)
    0 thirdPosition : q + S (p + S cut) = (q + p) + S (S cut)
    thirdPosition = trans (cong (q +) (plusSuccRightSucc p (S cut))) (plusAssociative q p (S (S cut)))
    0 thirdDistance : rootDistance ne ke actual (q + S (p + S cut)) = q + p
    thirdDistance = trans (forEntry lastEntry (There (There Here)))
      (trans (cong2 minus thirdPosition thirdTarget) (removeCutKeepDelay (q+p) (S (S cut))))
    0 vector : map (\e => rootDistance ne ke actual (catalogOrdinal e)) (scanRootCatalog 0 actual) = [0, p, q+p]
    vector = trans (cong (map (\e => rootDistance ne ke actual (catalogOrdinal e))) actualCatalog)
      (cong2 (::) firstDistance (cong2 (::) nextDistance (cong (:: []) thirdDistance)))

||| Actual coordinates of the two kinds of native one-cell motion.
||| A second-root move leaves the third absolute slot and distance fixed;
||| both kinds decrease the old total sum by exactly one on this class.
export
0 twoDelayDropArithmetic : (p, q : Nat) ->
  (q + S p = S q + p,
   S p + (q + S p) = S (p + (S q + p)),
   p + (S q + p) = S (p + (q + p)))
twoDelayDropArithmetic p q =
  (sym (plusSuccRightSucc q p), cong (\later => S (p + later)) (sym (plusSuccRightSucc q p)),
   sym (plusSuccRightSucc p (q+p)))
