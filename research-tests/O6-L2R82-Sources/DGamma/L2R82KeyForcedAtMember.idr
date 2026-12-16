module DGamma.L2R82KeyForcedAtMember

import Prelude.Interfaces
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R23GroupRanks

%default total
%unbound_implicits off

||| At an actual catalog member the ordinal query tests precisely that
||| row's bounded scan. Strict native slot order excludes every other row.
export
0 keyForcedAtMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 trail)) ->
  keyForcedOrdinal ne ke trail (catalogOrdinal entry) =
    not (null (scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) trail))
keyForcedAtMember {name} {key} {world} {error} {value} ne ke trail entry member = atMember (nativeSlotOrder 0 trail) entry member
  where
    hit : RootCatalogEntry name key world error value -> Bool
    hit row = not (null (scanReleaseOrdinals ne ke (catalogComponent row) 0 (catalogOrdinal row) trail))

    test : Nat -> RootCatalogEntry name key world error value -> Bool
    test target row = (==) @{the (Eq Nat) %search} (catalogOrdinal row) target && hit row

    0 same : (n : Nat) -> (==) @{the (Eq Nat) %search} n n = True
    same Z = Refl
    same (S n) = same n

    0 notSame : (large, small : Nat) -> (0 strict : LT small large) -> (==) @{the (Eq Nat) %search} large small = False
    notSame (S n) Z strict = Refl
    notSame (S n) (S m) (LTESucc strict) = notSame n m strict

    0 notSameRev : (small, large : Nat) -> (0 strict : LT small large) -> (==) @{the (Eq Nat) %search} small large = False
    notSameRev Z (S n) strict = Refl
    notSameRev (S n) (S m) (LTESucc strict) = notSameRev n m strict

    0 orEnd : (bit : Bool) -> (bit || False) = bit
    orEnd False = Refl
    orEnd True = Refl

    0 tooLate : {floor, target : Nat} -> {rows : List (RootCatalogEntry name key world error value)} ->
      (ordered : SlotOrder floor rows) -> (0 early : LT target floor) -> (acc : Bool) ->
      foldl (\seen, row => seen || test target row) acc rows = acc
    tooLate SlotEnd early acc = Refl
    tooLate {target} (SlotBirth {entry = row} atLeast rest) early acc =
      rewrite notSame (catalogOrdinal row) target (transitive early atLeast) in
      trans (tooLate rest (lteSuccRight (transitive early atLeast)) (acc || False)) (orEnd acc)

    0 atMember : {floor : Nat} -> {rows : List (RootCatalogEntry name key world error value)} ->
      (ordered : SlotOrder floor rows) -> (row : RootCatalogEntry name key world error value) ->
      (0 present : Elem row rows) -> any (test (catalogOrdinal row)) rows = hit row
    atMember (SlotBirth atLeast rest) row Here = rewrite same (catalogOrdinal row) in
      tooLate rest reflexive (hit row)
    atMember (SlotBirth {entry = head} atLeast rest) row (There present) =
      rewrite notSameRev (catalogOrdinal head) (catalogOrdinal row) (rankLowerBound rest present) in
      atMember rest row present
