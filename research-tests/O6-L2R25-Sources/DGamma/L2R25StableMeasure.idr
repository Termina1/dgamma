module DGamma.L2R25StableMeasure

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Num
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ArbitraryDistanceBounds
import DGamma.L2R23ChainWord
import DGamma.L2R23GroupRanks
import DGamma.L2R23SelectedPhase
import DGamma.L2R23TwoDelayMeasure
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import DGamma.L2R25StablePhase
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Position in the very catalog emitted by the native scanner, with its
||| complete unprocessed suffix. Each step skips exactly one actual birth.
public export
data CatalogRankCursor : {item : Type} -> List item -> Nat -> List item -> Type where
  CatalogBegin : {item : Type} -> (allItems : List item) -> CatalogRankCursor allItems 0 allItems
  CatalogStep : {item : Type} -> {allItems, remaining : List item} -> {rank : Nat} ->
    (headItem : item) -> CatalogRankCursor allItems rank (headItem :: remaining) -> CatalogRankCursor allItems (S rank) remaining

||| Embed actual suffix membership into the exact earlier catalog rank.
||| No equality between alternative proofs of Elem is used.
export
0 selectedCatalogRank : {item : Type} -> {allItems, remaining : List item} -> {rank : Nat} -> {entry : item} ->
  CatalogRankCursor allItems rank remaining -> (found : Elem entry remaining) ->
  (full : Elem entry allItems ** length (earlierInCatalog full) = rank + length (earlierInCatalog found))
selectedCatalogRank (CatalogBegin allItems) found = (found ** Refl)
selectedCatalogRank (CatalogStep {rank} headItem before) found = case selectedCatalogRank before (There {y = headItem} found) of
  (full ** rankExact) => (full ** trans rankExact (sym (plusSuccRightSucc rank (length (earlierInCatalog found)))))

||| Each computed coordinate is the number of earlier delay labels, not
||| including any trailing delays after the last birth.
public export
0 nativeDelayVector : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> List (Action name key value world error) -> List Nat
nativeDelayVector d [] = []
nativeDelayVector d (ORetire _ :: tail) = nativeDelayVector (S d) tail
nativeDelayVector d (OInsert _ Root _ :: tail) = d :: nativeDelayVector d tail
nativeDelayVector d (_ :: tail) = nativeDelayVector d tail

0 sumDelayCons : (head : Nat) -> (tail : List Nat) -> sum (head :: tail) = head + sum tail
sumDelayCons head tail = shift head tail
  where
    0 shift : (acc : Nat) -> (terms : List Nat) -> foldl (+) acc terms = acc + foldl (+) 0 terms
    shift acc [] = sym (plusZeroRightNeutral acc)
    shift acc (x :: xs) = trans (shift (acc + x) xs)
      (trans (sym (plusAssociative acc x (foldl (+) 0 xs))) (cong (acc +) (sym (shift x xs))))

||| Every delay contributes exactly once for each later root, including the
||| delay prefixes propagated by earlier moves. This is measured on the
||| actual native word and proved for an arbitrary entering delay count.
export
0 weightNativeDelays : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {trace : Transitions first last} -> (d : Nat) -> (run : StableSchedule ne ke owner eligible base n trace) ->
  sum (nativeDelayVector d (chainWord trace)) = n * d + stableDelaySum run
weightNativeDelays d (StableEnd state) = Refl
weightNativeDelays d (StableWait {n} {rest} edge later) =
  trans (weightNativeDelays (S d) later)
    (trans (cong (\count => count + stableDelaySum later) (trans (multRightSuccPlus n d) (plusCommutative n (n * d))))
      (trans (sym (plusAssociative (n * d) n (stableDelaySum later))) (cong (n * d +) (sym (waitSum edge later)))))
weightNativeDelays {first} d (StableBirth {n} {mid} {rest} root comp checked noRelease foreign separate later) =
  trans (sumDelayCons d (nativeDelayVector d (chainWord rest)))
    (trans (cong (d +) (weightNativeDelays d later))
      (trans (plusAssociative d (n * d) (stableDelaySum later))
        (cong ((d + n * d) +) (sym (birthSum {first} {mid} root comp checked noRelease foreign separate later)))))

||| Follow the real suffix. A waiting cell increments the physical slot and
||| delay but leaves rank alone. A birth increments slot and rank and leaves
||| delay alone. This is the positional invariant, not supplied arithmetic.
0 readStableCoordinates : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {trace : Transitions first last} ->
  (full : List (RootCatalogEntry name key world error value)) -> (measure : Nat -> Nat) -> (cut, d, rank : Nat) ->
  (0 atRank : (entry : RootCatalogEntry name key world error value) -> (0 found : Elem entry full) ->
    measure (catalogOrdinal entry) = minus (catalogOrdinal entry) (cut + length (earlierInCatalog found))) ->
  (run : StableSchedule ne ke owner eligible base n trace) ->
  CatalogRankCursor full rank (labelCatalog (d + (cut + rank)) (chainWord trace)) ->
  map (\entry => measure (catalogOrdinal entry)) (labelCatalog (d + (cut + rank)) (chainWord trace)) = nativeDelayVector d (chainWord trace)
readStableCoordinates full measure cut d rank atRank (StableEnd state) cursor = Refl
readStableCoordinates full measure cut d rank atRank (StableWait edge later) cursor =
  readStableCoordinates full measure cut (S d) rank atRank later cursor
readStableCoordinates {name} {key} {world} {error} {value} full measure cut d rank atRank
  (StableBirth {rest} root comp checked noRelease foreign separate later) cursor =
  cong2 (::) thisBirth (trans (cong (\slot => map (\entry => measure (catalogOrdinal entry)) (labelCatalog slot (chainWord rest))) nextSlot)
    (readStableCoordinates full measure cut d (S rank) atRank later nextCursor))
  where
    0 this : RootCatalogEntry name key world error value
    this = MkRootCatalogEntry (d + (cut + rank)) root comp
    0 thisBirth : measure (d + (cut + rank)) = d
    thisBirth = case selectedCatalogRank cursor Here of
      (found ** actualRank) => trans (atRank this found)
        (trans (cong (minus (d + (cut + rank))) (cong (cut +) (trans actualRank (plusZeroRightNeutral rank)))) (removeCutKeepDelay d (cut + rank)))
    0 nextSlot : S (d + (cut + rank)) = d + (cut + S rank)
    nextSlot = trans (plusSuccRightSucc d (cut + rank)) (cong (d +) (plusSuccRightSucc cut rank))
    0 nextCursor : CatalogRankCursor full (S rank) (labelCatalog (d + (cut + S rank)) (chainWord rest))
    nextCursor = replace {p = \slot => CatalogRankCursor full (S rank) (labelCatalog slot (chainWord rest))} nextSlot (CatalogStep this cursor)

||| Complete original old distance vector on the genuine reached or source
||| trail. The same-anchor target formula is discharged for EACH member of
||| its actual catalog; there is no independent candidate catalog or rank.
export
0 fullStableDistances : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} -> {initial, boundary, first, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {rest : Transitions first last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (run : StableSchedule ne ke owner eligible base n rest) ->
  map (\e => rootDistance ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run) (catalogOrdinal e))
    (scanRootCatalog 0 (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run)) = 0 :: nativeDelayVector 0 (chainWord rest)
fullStableDistances {name} {key} {world} {error} {value} {ne} {ke} {seed} {owner} {eligible} {n} {seedComp} {history} {rest}
  base ready seedCheck run = trans (cong (map (dist . catalogOrdinal)) reads) (cong2 (::) seedZero nextDistances)
  where
    0 cut : Nat
    cut = S (soleReleaseSlot ready)
    0 actual : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value
      (appendTransitions history (MoreTransitions (Fired ne ke (OInsert seed Root seedComp) OInsertTag seedCheck) rest))
    actual = wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run
    0 dist : Nat -> Nat
    dist = rootDistance ne ke actual
    0 full : List (RootCatalogEntry name key world error value)
    full = scanRootCatalog 0 actual
    0 seedEntry : RootCatalogEntry name key world error value
    seedEntry = MkRootCatalogEntry cut seed seedComp
    0 slotExact : transitionCount history + 0 = cut
    slotExact = trans (plusZeroRightNeutral (transitionCount history)) (releaseCompletesPrefix ready)
    0 slotOne : S cut = cut + 1
    slotOne = trans (cong S (sym (plusZeroRightNeutral cut))) (plusSuccRightSucc cut 0)
    0 tailTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value rest
    tailTrail = observedGroupTrail (observeStableSchedule run)
    0 restCatalog : List (RootCatalogEntry name key world error value)
    restCatalog = labelCatalog (cut + 1) (chainWord rest)
    0 reads : full = seedEntry :: restCatalog
    reads = trans (fst (orderedWholeScans base ready seedCheck (observeStableSchedule run) seedComp cut))
      (trans (cong (\slot => MkRootCatalogEntry slot seed seedComp :: scanRootCatalog (S slot) tailTrail) slotExact)
        (cong (seedEntry ::) (trans (catalogFromNativeLabels (S cut) tailTrail)
          (trans (cong (labelCatalog (S cut)) (trailChainWord tailTrail)) (cong (\slot => labelCatalog slot (chainWord rest)) slotOne)))))
    0 atRank : (entry : RootCatalogEntry name key world error value) -> (0 found : Elem entry full) ->
      dist (catalogOrdinal entry) = minus (catalogOrdinal entry) (cut + length (earlierInCatalog found))
    atRank entry found = rewrite nativeGroupCommonAnchor {ne} {ke} {seed} {owner} {seedComp} base ready seedCheck
      (observeStableSchedule run) entry found in
      cong (minus (catalogOrdinal entry)) (fst (nativeSameAnchorTargetBound {ne} {ke} {seed} {owner} {seedComp}
        base ready seedCheck (observeStableSchedule run) entry found))
    0 cursor : CatalogRankCursor full 0 (seedEntry :: restCatalog)
    cursor = replace {p = CatalogRankCursor full 0} reads (CatalogBegin full)
    0 seedZero : dist cut = 0
    seedZero = case selectedCatalogRank cursor Here of
      (found ** rankExact) => trans (atRank seedEntry found)
        (trans (cong (minus cut . (cut +)) rankExact) (trans (cong (minus cut) (plusZeroRightNeutral cut)) (sym (minusZeroN cut))))
    0 nextDistances : map (dist . catalogOrdinal) restCatalog = nativeDelayVector 0 (chainWord rest)
    nextDistances = readStableCoordinates full dist cut 0 1 atRank run (CatalogStep seedEntry cursor)

||| Original totalDistance is exactly the constructed finite compaction
||| potential, not just bounded by it or supplied as a decrease assumption.
export
0 stableScalarExact : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} -> {initial, boundary, first, last : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {rest : Transitions first last} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  (run : StableSchedule ne ke owner eligible base n rest) ->
  totalDistance ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck run) = stableDelaySum run
stableScalarExact {ne} {ke} {seed} {seedComp} {n} {rest} base ready seedCheck run =
  trans (cong sum (fullStableDistances {ne} {ke} {seed} {seedComp} base ready seedCheck run))
    (trans (sumDelayCons 0 (nativeDelayVector 0 (chainWord rest)))
      (trans (weightNativeDelays 0 run) (cong (+ stableDelaySum run) (multZeroRightZero n))))

0 noBirthsNoPotential : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {rest : Transitions first last} -> (run : StableSchedule ne ke owner eligible base 0 rest) -> stableDelaySum run = 0
noBirthsNoPotential (StableEnd state) = Refl
noBirthsNoPotential (StableWait edge later) = trans (waitSum edge later) (noBirthsNoPotential later)

||| Compactness is the structural input, not a conclusion guessed from
||| saturating distance. All native trailing delays have no later births.
export
0 compactPotentialZero : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {rest : Transitions first last} -> {run : StableSchedule ne ke owner eligible base n rest} -> CompactStable run -> stableDelaySum run = 0
compactPotentialZero (CompactDelayTail tail) = noBirthsNoPotential tail
compactPotentialZero {first} (CompactKeepBirth {mid} root comp checked noRelease foreign separate tail shape) =
  trans (birthSum {first} {mid} root comp checked noRelease foreign separate tail) (compactPotentialZero shape)

||| Counts the real linked constructors of the path. Since every single
||| generated adjacent hop costs exactly one, finishing at potential zero
||| yields an exact, not upper-bound, normalization move count.
export
0 stablePathCost : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, oldEnd, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {old : Transitions first oldEnd} -> {rest : Transitions first last} ->
  {source : StableSchedule ne ke owner eligible base n old} -> {terminal : StableSchedule ne ke owner eligible base n rest} ->
  (moves : StableMotion source terminal) -> stableDelaySum source = stableMotionLength moves + stableDelaySum terminal
stablePathCost (StableIdle run) = Refl
stablePathCost (StableHop via local external endpoint one more) = trans one (cong S (stablePathCost more))

||| Every produced full compaction has exactly its actual structural
||| potential in native hops. Any numeric fixture can use this theorem
||| without normalizing the compound replay and comparing traces.
export
0 compactNativeCost : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {rest : Transitions first last} -> {run : StableSchedule ne ke owner eligible base n rest} ->
  (result : StableCompaction name key world error value ne ke owner eligible base n run) ->
  stableMotionLength (compactMotion result) = stableDelaySum run
compactNativeCost result = sym (trans (stablePathCost (compactMotion result))
  (trans (cong (stableMotionLength (compactMotion result) +) (compactPotentialZero (compactShape result)))
    (plusZeroRightNeutral (stableMotionLength (compactMotion result)))))

||| Original scalar at the endpoints of every genuine hop of this ONE
||| stable motion, on the same whole native frames used for its phases.
public export
0 WholeHopScalars : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} -> {initial, boundary, first, leftEnd, rightEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  {from : StableSchedule ne ke owner eligible base n left} -> {to : StableSchedule ne ke owner eligible base n right} ->
  StableMotion from to -> Type
WholeHopScalars base seedCheck (StableIdle run) = ()
WholeHopScalars {ne} {ke} {seed} {seedComp} base seedCheck {from} (StableHop through local external endpoint one more) =
  (totalDistance ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck from) =
     S (totalDistance ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck through)),
   WholeHopScalars {ne} {ke} {seed} {seedComp} base seedCheck more)

||| No decrease assumption between separately computed scalar measures.
||| StableHop's derived exact-one law is transported through two actual
||| complete scanner calculations, at the very incident native vertices.
export
0 measureEveryStableHop : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} -> {initial, boundary, first, leftEnd, rightEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  {from : StableSchedule ne ke owner eligible base n left} -> {to : StableSchedule ne ke owner eligible base n right} ->
  (moves : StableMotion from to) -> WholeHopScalars {ne} {ke} {seed} {seedComp} base seedCheck moves
measureEveryStableHop base ready seedCheck (StableIdle run) = ()
measureEveryStableHop {ne} {ke} {seed} {seedComp} base ready seedCheck {from} (StableHop through local external endpoint one more) =
  (trans (stableScalarExact {ne} {ke} {seed} {seedComp} base ready seedCheck from)
     (trans one (cong S (sym (stableScalarExact {ne} {ke} {seed} {seedComp} base ready seedCheck through)))),
   measureEveryStableHop {ne} {ke} {seed} {seedComp} base ready seedCheck more)

||| Original endpoint scalar zero and exact number of native hops; neither
||| is used as a substitute for the independently constructed placement.
export
0 measuredCompactCost : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {seedComp : Component key value world error} -> {initial, boundary, first, oldEnd : SystemState name key value world error} ->
  {history : Transitions initial boundary} -> {old : Transitions first oldEnd} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history) ->
  (ready : ReleaseCompletePrefix name key world error value ne ke owner seedComp base) ->
  (0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root seedComp) boundary = Just (OInsertTag, first)) ->
  {source : StableSchedule ne ke owner eligible base n old} ->
  (result : StableCompaction name key world error value ne ke owner eligible base n source) ->
  (stableMotionLength (compactMotion result) = totalDistance ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck source),
   totalDistance ne ke (wholeStableTrail {ne} {ke} {seed} {seedComp} base seedCheck (compactSchedule result)) = 0)
measuredCompactCost {ne} {ke} {seed} {seedComp} base ready seedCheck {source} result =
  (trans (compactNativeCost result) (sym (stableScalarExact {ne} {ke} {seed} {seedComp} base ready seedCheck source)),
   trans (stableScalarExact {ne} {ke} {seed} {seedComp} base ready seedCheck (compactSchedule result)) (compactPotentialZero (compactShape result)))
