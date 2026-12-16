module DGamma.L2R82CatalogThroughRank

import Data.List
import Data.List.Elem
import Data.Maybe
import DGamma.Metatheory
import Data.Nat
import DGamma.L2R5RootCatalog
import DGamma.L2R22GroupMeasure
import DGamma.L2R23GroupRanks
import DGamma.L2R7Classifier
import DGamma.L2R74CatalogThroughMember
import DGamma.L2R82CatalogReadMember

%default total
%unbound_implicits off

||| Rewrite the actual eligibility filter as the inclusive prefix of the
||| observed rank. No global root-name injectivity is needed.
export
0 catalogThroughRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {floor : Nat} -> {rows : List (RootCatalogEntry name key world error value)} ->
  (ordered : SlotOrder floor rows) -> (slot : Nat) -> (item : RootCatalogEntry name key world error value) ->
  (0 read : head' (drop slot rows) = Just item) ->
  filter (\row => catalogOrdinal row <= catalogOrdinal item) rows = take (S slot) rows
catalogThroughRank SlotEnd slot item read = absurd (catalogReadMember [] slot item read)
catalogThroughRank ordered@(SlotBirth {entry} {later} _ _) Z item read =
  replace {p = \seen => filter (\row => catalogOrdinal row <= catalogOrdinal seen) (entry :: later) = [entry]} (justInjective read)
    (catalogThroughMember entry ordered Here)
catalogThroughRank (SlotBirth {entry} {later} _ rest) (S slot) item read =
  trans (filterObservedHead (\row => catalogOrdinal row <= catalogOrdinal item) entry later True
    (lteToLeTrue (lteSuccLeft (rankLowerBound rest (catalogReadMember later slot item read)))))
    (cong (entry ::) (catalogThroughRank rest slot item read))
