module DGamma.L2R80YieldRemoveLists

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R14LocalOperations

%default total
%unbound_implicits off

||| Equality of ordered rows is recovered only AFTER retiring and erasing
||| Child 5. The foreign Root keeps its place above the shared residual.
export
0 yieldRemoveLists : {row : Type} -> (root : Nat) -> (0 distinct : Not (the Nat 5 = root)) ->
  (rootRow, child, retired : row) -> (base : List (Binding Nat (\_ => row))) ->
  (deleteEntries @{fst fixtureDictionaries} 5 (replaceEntries @{fst fixtureDictionaries} 5 retired
      (Bind root rootRow :: Bind 5 child :: base)) = Bind root rootRow :: base,
   deleteEntries @{fst fixtureDictionaries} 5 (replaceEntries @{fst fixtureDictionaries} 5 retired
      (Bind 5 child :: Bind root rootRow :: base)) = Bind root rootRow :: base)
yieldRemoveLists root distinct rootRow child retired base =
  (trans (cong (deleteEntries @{fst fixtureDictionaries} 5)
      (localReplaceFreshHead (fst fixtureDictionaries) 5 root retired rootRow (Bind 5 child :: base)
        distinct (decEq @{fst fixtureDictionaries} 5 root) Refl))
    (localDeleteFreshHead (fst fixtureDictionaries) 5 root rootRow (Bind 5 retired :: base)
      distinct (decEq @{fst fixtureDictionaries} 5 root) Refl), Refl)
