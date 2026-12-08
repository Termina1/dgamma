module DGamma.CP5R216NativeReplayOrder

import DGamma.Core
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5R216ReleaseOrder
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 adjacentFirstComesFromSecond : (p : Nat) -> {from : Nat} -> AdjacentSwapOrdinalRelation p p from -> from = S p
adjacentFirstComesFromSecond p (AdjacentPrefixOrdinal before) = void (adjacentPrefixNotMovedRight before)
adjacentFirstComesFromSecond p AdjacentMovedRightOrdinal = Refl
adjacentFirstComesFromSecond p (AdjacentSuffixOrdinal after) = void (adjacentMovedRightNotSuffix after)

0 adjacentSecondComesFromFirst : (p : Nat) -> {from : Nat} -> AdjacentSwapOrdinalRelation p (S p) from -> from = p
adjacentSecondComesFromFirst p (AdjacentPrefixOrdinal before) = void (adjacentPrefixNotMovedLeft before)
adjacentSecondComesFromFirst p AdjacentMovedLeftOrdinal = Refl
adjacentSecondComesFromFirst p (AdjacentSuffixOrdinal after) = void (adjacentMovedLeftNotSuffix after)
