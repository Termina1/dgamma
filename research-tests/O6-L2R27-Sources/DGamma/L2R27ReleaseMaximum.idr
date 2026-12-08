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
