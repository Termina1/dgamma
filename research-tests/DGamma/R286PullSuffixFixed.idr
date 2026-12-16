module DGamma.R286PullSuffixFixed

import Control.Relation
import Data.List.Quantifiers
import Data.Nat
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.R282PullSiteOrdinals

%default total
%unbound_implicits off

||| All crossings are strictly before the pending slot. A strict suffix
||| coordinate lies in the fixed suffix of every transposition, even in
||| reverse execution order.
public export
0 r286PullSuffixFixed : (pending : Nat) -> (sites : List Nat) ->
  All (\site => LT site pending) sites -> (at : Nat) -> LT pending at ->
  r282PullSiteOrdinals sites at = at
r286PullSuffixFixed pending [] [] at past = Refl
r286PullSuffixFixed pending (site :: rest) (earlier :: tail) at past =
  trans (cong (\slot => DPair.fst (adjacentSwapOrdinalExhaustive site slot))
    (r286PullSuffixFixed pending rest tail at past))
    (sym (o19AdjacentSourceOrdinalExact site at at (AdjacentSuffixOrdinal (transitive (LTESucc earlier) past))))
