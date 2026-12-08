module DGamma.CP5R216ReleaseOrder

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5O19CartesianLengthSpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| For a true adjacent permutation exactly one ordered pair can invert.
||| The hypothesis excludes precisely that pair of target coordinates.
export
0 adjacentOutsidePairStrict : (p, i, j, oi, oj : Nat) ->
  AdjacentSwapOrdinalRelation p i oi -> AdjacentSwapOrdinalRelation p j oj ->
  LT i j -> ((i = p, j = S p) -> Void) -> LT oi oj
adjacentOutsidePairStrict _ _ _ _ _ (AdjacentPrefixOrdinal l) (AdjacentPrefixOrdinal r) ordered safe = ordered
adjacentOutsidePairStrict _ _ _ _ _ (AdjacentPrefixOrdinal l) AdjacentMovedRightOrdinal ordered safe = lteSuccRight l
adjacentOutsidePairStrict _ _ _ _ _ (AdjacentPrefixOrdinal l) AdjacentMovedLeftOrdinal ordered safe = l
adjacentOutsidePairStrict _ _ _ _ _ (AdjacentPrefixOrdinal l) (AdjacentSuffixOrdinal r) ordered safe = ordered
adjacentOutsidePairStrict _ _ _ _ _ AdjacentMovedRightOrdinal (AdjacentPrefixOrdinal r) ordered safe =
  void (succNotLTEpred (transitive ordered (lteSuccLeft r)))
adjacentOutsidePairStrict _ _ _ _ _ AdjacentMovedRightOrdinal AdjacentMovedRightOrdinal ordered safe = void (succNotLTEpred ordered)
adjacentOutsidePairStrict _ _ _ _ _ AdjacentMovedRightOrdinal AdjacentMovedLeftOrdinal ordered safe = void (safe (Refl, Refl))
adjacentOutsidePairStrict _ _ _ _ _ AdjacentMovedRightOrdinal (AdjacentSuffixOrdinal r) ordered safe = r
adjacentOutsidePairStrict _ _ _ _ _ AdjacentMovedLeftOrdinal (AdjacentPrefixOrdinal r) ordered safe =
  void (adjacentSeparatedBoundsImpossible ordered r)
adjacentOutsidePairStrict _ _ _ _ _ AdjacentMovedLeftOrdinal AdjacentMovedRightOrdinal ordered safe = void (adjacentTwoSuccNotLTE ordered)
adjacentOutsidePairStrict _ _ _ _ _ AdjacentMovedLeftOrdinal AdjacentMovedLeftOrdinal ordered safe = void (succNotLTEpred ordered)
adjacentOutsidePairStrict _ _ _ _ _ AdjacentMovedLeftOrdinal (AdjacentSuffixOrdinal r) ordered safe = lteSuccLeft r
adjacentOutsidePairStrict _ _ _ _ _ (AdjacentSuffixOrdinal l) (AdjacentPrefixOrdinal r) ordered safe = ordered
adjacentOutsidePairStrict _ _ _ _ _ (AdjacentSuffixOrdinal l) AdjacentMovedRightOrdinal ordered safe =
  void (adjacentTwoSuccNotLTE (transitive l (lteSuccLeft ordered)))
adjacentOutsidePairStrict _ _ _ _ _ (AdjacentSuffixOrdinal l) AdjacentMovedLeftOrdinal ordered safe =
  void (succNotLTEpred (transitive l (lteSuccLeft ordered)))
adjacentOutsidePairStrict _ _ _ _ _ (AdjacentSuffixOrdinal l) (AdjacentSuffixOrdinal r) ordered safe = ordered
