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
