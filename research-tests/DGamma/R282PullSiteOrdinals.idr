module DGamma.R282PullSiteOrdinals

import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Pull a coordinate back through the physical transpositions in reverse
||| execution order. Each node exchanges just its two neighboring slots.
public export
0 r282PullSiteOrdinals : List Nat -> Nat -> Nat
r282PullSiteOrdinals [] at = at
r282PullSiteOrdinals (site :: rest) at =
  DPair.fst (adjacentSwapOrdinalExhaustive site (r282PullSiteOrdinals rest at))
