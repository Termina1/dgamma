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
