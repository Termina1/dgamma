module DGamma.L2R27ReleaseMaximum

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R7PlacedCoverage
import DGamma.L2R23SelectedMaximum
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Every member of the native filter really satisfies its test.
export
0 witnessedFilterTest : {a : Type} -> (test : a -> Bool) -> (items : List a) ->
  (item : a) -> (0 kept : Elem item (filter test items)) -> test item = True
witnessedFilterTest test [] item kept = absurd kept
witnessedFilterTest {a} test (head :: tail) item kept = consume (test head) Refl kept
  where
    0 fromCons : (wanted : a) -> (0 exact : test head = True) -> (0 member : Elem wanted (head :: filter test tail)) -> test wanted = True
    fromCons _ exact Here = exact
    fromCons wanted exact (There later) = witnessedFilterTest test tail wanted later
    0 consume : (bit : Bool) -> (0 exact : test head = bit) ->
      (0 member : Elem item (filter test (head :: tail))) -> test item = True
    consume False exact member = witnessedFilterTest test tail item
      (replace {p = Elem item} (rewrite exact in Refl) member)
    consume True exact member = fromCons item exact (replace {p = Elem item} (rewrite exact in Refl) member)

||| Boundedness is closed under the actual concatMap left fold. This is a
||| universal member bound, not an equality of catalog or scan lists.
export
0 nativeFlattenBound : {a, b : Type} -> (f : a -> List b) -> (p : b -> Type) -> (items : List a) ->
  (0 each : (item : a) -> (0 member : Elem item items) -> (n : b) -> (0 hit : Elem n (f item)) -> p n) ->
  (n : b) -> (0 member : Elem n (concatMap f items)) -> p n
nativeFlattenBound f p items each n member = carry [] items (\_, absent => absurd absent) each n member
  where
    0 appendBound : (l, r : List b) ->
      (0 aBound : (v : b) -> (0 inLeft : Elem v l) -> p v) ->
      (0 bBound : (v : b) -> (0 inRight : Elem v r) -> p v) ->
      (v : b) -> (0 hit : Elem v (l ++ r)) -> p v
    appendBound [] r aBound bBound v hit = bBound v hit
    appendBound (a :: l) r aBound bBound _ Here = aBound a Here
    appendBound (_ :: l) r aBound bBound v (There later) =
      appendBound l r (\w, prior => aBound w (There prior)) bBound v later
    0 carry : (acc : List b) -> (rest : List a) ->
      (0 fromAcc : (v : b) -> (0 earlier : Elem v acc) -> p v) ->
      (0 fromRest : (source : a) -> (0 inRest : Elem source rest) -> (v : b) -> (0 later : Elem v (f source)) -> p v) ->
      (v : b) -> (0 found : Elem v (foldl (\prior, item => prior ++ f item) acc rest)) -> p v
    carry acc [] fromAcc fromRest v found = fromAcc v found
    carry acc (source :: rest) fromAcc fromRest v found =
      carry (acc ++ f source) rest (appendBound acc (f source) fromAcc (fromRest source Here))
        (\next, there => fromRest next (There there)) v found

||| Any authentic hit from one included catalog entry belongs to the
||| flattened scan, regardless of earlier or later catalog entries.
export
0 nativeFlattenHit : {a, b : Type} -> (f : a -> List b) -> (items : List a) ->
  (item : a) -> (0 member : Elem item items) -> (n : b) ->
  (0 hit : Elem n (f item)) -> Elem n (concatMap f items)
nativeFlattenHit f items item member n hit = carry item [] items member hit
  where
    0 appendR : (l, r : List b) -> (0 here : Elem n r) -> Elem n (l ++ r)
    appendR [] r here = here
    appendR (_ :: l) r here = There (appendR l r here)
    0 appendL : (l, r : List b) -> (0 here : Elem n l) -> Elem n (l ++ r)
    appendL [] r here = absurd here
    appendL (_ :: l) r Here = Here
    appendL (_ :: l) r (There later) = There (appendL l r later)
    0 retains : (acc : List b) -> (rest : List a) ->
      (0 found : Elem n acc) -> Elem n (foldl (\prior, e => prior ++ f e) acc rest)
    retains acc [] found = found
    retains acc (head :: rest) found = retains (acc ++ f head) rest (appendL acc (f head) found)
    0 carry : (wanted : a) -> (acc : List b) -> (rest : List a) ->
      (0 inRest : Elem wanted rest) -> (0 known : Elem n (f wanted)) -> Elem n (foldl (\prior, e => prior ++ f e) acc rest)
    carry wanted acc (_ :: rest) Here known = retains (acc ++ f wanted) rest (appendR acc (f wanted) known)
    carry wanted acc (head :: rest) (There later) known = carry wanted (acc ++ f head) rest later known

||| An authentic root's own hit immediately before its birth reaches the
||| true maximum across ALL eligible catalog scans, not just its own scan.
export
0 adjacentHitForcesAndAttains : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (release : Nat) -> (root : name) -> (comp : Component key value world error) ->
  (0 member : Elem (MkRootCatalogEntry (S release) root comp) (scanRootCatalog 0 trail)) ->
  (0 hit : Elem release (scanReleaseOrdinals ne ke comp 0 (S release) trail)) ->
  (anchorOf ne ke trail (S release) = Just (S release), ForcedOnTrace ne ke trail (S release))
adjacentHitForcesAndAttains ne ke trail release root comp member hit =
  (attainedReleaseMaximum release (concatMap scan (filter keep (scanRootCatalog 0 trail)))
    (nativeFlattenBound scan (\n => LTE n release) (filter keep (scanRootCatalog 0 trail)) each)
    (nativeFlattenHit scan (filter keep (scanRootCatalog 0 trail)) (MkRootCatalogEntry (S release) root comp)
      (filterMemberObserved keep (MkRootCatalogEntry (S release) root comp) member True sameBound Refl) release hit),
   KeyForces (elemMap catalogOrdinal member)
     (anyMappedMember id seeded (scanRootCatalog 0 trail) (MkRootCatalogEntry (S release) root comp)
       (elemMap id member) (rewrite natSelf (S release) in nonempty _ hit)))
  where
    keep : RootCatalogEntry name key world error value -> Bool
    keep entry = catalogOrdinal entry <= S release
    scan : RootCatalogEntry name key world error value -> List Nat
    scan entry = scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) trail
    seeded : RootCatalogEntry name key world error value -> Bool
    seeded entry = catalogOrdinal entry == S release && not (null (scan entry))
    0 natSelf : (n : Nat) -> (n == n) = True
    natSelf Z = Refl
    natSelf (S n) = natSelf n
    0 nonempty : (items : List Nat) -> (0 present : Elem release items) -> not (null items) = True
    nonempty [] present = absurd present
    nonempty (_ :: _) present = Refl
    0 sameBound : (S release <= S release) = True
    sameBound = lteToLeTrue (reflexive {x = S release})
    0 each : (source : RootCatalogEntry name key world error value) ->
      (0 included : Elem source (filter keep (scanRootCatalog 0 trail))) -> (n : Nat) -> (0 reached : Elem n (scan source)) -> LTE n release
    each source included n reached = peel (transitive
      (releaseMemberStrictlyBefore ne ke (catalogComponent source) 0 (catalogOrdinal source) trail n reached)
      (lteReflectsLTE (catalogOrdinal source) (S release)
        (trans (sym (leToLte (catalogOrdinal source) (S release)))
          (witnessedFilterTest keep (scanRootCatalog 0 trail) source included))))
      where
        0 peel : LT n (S release) -> LTE n release
        peel (LTESucc earlier) = earlier
