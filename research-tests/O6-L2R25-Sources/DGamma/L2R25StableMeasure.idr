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
