module DGamma.L2R82FilterConfinedReleases

import Data.List
import Data.List.Elem
import Data.Nat
import DGamma.L2R22GroupMeasure
import DGamma.L2R23GroupRanks

%default total
%unbound_implicits off

||| Filtering the ordered release list before a larger cut drops nothing.
export
0 filterConfinedReleases : (hits : List Nat) -> (cut, bound : Nat) ->
  (0 enough : LTE cut bound) -> (0 early : (slot : Nat) -> (0 member : Elem slot hits) -> LT slot cut) ->
  filter (\slot => slot < bound) hits = hits
filterConfinedReleases [] cut bound enough early = Refl
filterConfinedReleases (slot :: rest) cut bound enough early =
  trans (filterObservedHead (\at => at < bound) slot rest True
    (fst (rankComparison slot bound) (transitive (early slot Here) enough)))
    (cong (slot ::) (filterConfinedReleases rest cut bound enough (\at, member => early at (There member))))
