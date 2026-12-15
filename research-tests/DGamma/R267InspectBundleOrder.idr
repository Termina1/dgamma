module DGamma.R267InspectBundleOrder

import Control.Relation
import Data.Nat
import DGamma.R267BundleOrder

%default total
%unbound_implicits off

||| Inspect consecutive image coordinates. Stop only at an actual
||| non-increase, retaining any earlier adjacency and gap evidence.
public export
r267InspectBundleOrder : (points : List Nat) -> R267BundleOrder points
r267InspectBundleOrder [] = R267OrderEnd
r267InspectBundleOrder [_] = R267OrderOne
r267InspectBundleOrder (left :: right :: tail) = case isLT left right of
  No refusal => R267OrderRefusal (notLTImpliesGTE refusal)
  Yes increasing => case isLT (S left) right of
    Yes gap => R267OrderGap gap (r267InspectBundleOrder (right :: tail))
    No tight => R267OrderAdjacent (antisymmetric increasing (notLTImpliesGTE tight)) (r267InspectBundleOrder (right :: tail))
