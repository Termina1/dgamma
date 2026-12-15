module DGamma.CP5L3R14CrossedRankGraph

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R14CatalogRank
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14RankGraph
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14StrictIfRanked
import DGamma.CP5L3R14TagSignature
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| 0 -> 1, 0 -> 2, 1 -> 3; all other listed slots are untagged.
public export
0 l3r14CrossedRankGraph : L3R14RankGraph l3r14CrossedRankRows l3r14CrossedCatalog
l3r14CrossedRankGraph = [
  [LTESucc LTEZero, LTESucc LTEZero, ()],
  [LTESucc (LTESucc LTEZero), ()],
  [()],
  []]
