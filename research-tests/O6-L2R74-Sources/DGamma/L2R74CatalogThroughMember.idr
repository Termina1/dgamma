module DGamma.L2R74CatalogThroughMember

import Data.List
import Data.List.Elem
import Data.Nat
import DGamma.Calculus
import DGamma.L2R5RootCatalog
import DGamma.L2R7Classifier
import DGamma.L2R22GroupMeasure
import DGamma.L2R23GroupRanks
import DGamma.L2R31CausalAnchor

%default total
%unbound_implicits off

||| Read through the actual selected member in a generated SlotOrder.
||| The selected row is retained; the native order rejects all later rows.
export
0 catalogThroughMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {floor : Nat} -> {entries : List (RootCatalogEntry name key world error value)} ->
  (selected : RootCatalogEntry name key world error value) ->
  (0 ordered : SlotOrder floor entries) -> (0 member : Elem selected entries) ->
  filter (\e => catalogOrdinal e <= catalogOrdinal selected) entries = earlierInCatalog member ++ [selected]
catalogThroughMember selected SlotEnd member = absurd member
catalogThroughMember selected (SlotBirth {later} _ rest) Here =
  trans (filterObservedHead (\e => catalogOrdinal e <= catalogOrdinal selected) selected later True (lteToLeTrue reflexive))
    (cong (selected ::) (trans (cong (filter (\e => catalogOrdinal e <= catalogOrdinal selected)) (sym (appendNilRightNeutral later)))
      (filterOrderedSplit (\e => catalogOrdinal e <= catalogOrdinal selected) later []
        (\e, mem => rejected (catalogOrdinal e) (catalogOrdinal selected) (rankLowerBound rest mem)) (\_, no => absurd no))))
  where
    0 rejected : (n, m : Nat) -> (0 bound : LT m n) -> (n <= m) = False
    rejected Z m bound = absurd bound
    rejected (S n) Z bound = Refl
    rejected (S n) (S m) (LTESucc bound) = rejected n m bound
catalogThroughMember selected (SlotBirth {entry} {later} _ rest) (There member) =
  trans (filterObservedHead (\e => catalogOrdinal e <= catalogOrdinal selected) entry later True
    (lteToLeTrue (lteSuccLeft (rankLowerBound rest member))))
    (cong (entry ::) (catalogThroughMember selected rest member))
