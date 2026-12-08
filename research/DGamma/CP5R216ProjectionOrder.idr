module DGamma.CP5R216ProjectionOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableMappedOrderSpike
import DGamma.CP5O20SupportedReferenceSpike
import DGamma.CP5R216RightReleaseRanges
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 noBeforeUniqueHead : {a : Type} -> {x, y : a} -> {tail : List a} -> Not (Elem y tail) -> BeforeIn x y (y :: tail) -> Void
noBeforeUniqueHead absent (BeforeHere later) = absent later
noBeforeUniqueHead absent (BeforeThere earlier) = absent (laterMember earlier)
  where
    0 laterMember : {xs : List a} -> BeforeIn x y xs -> Elem y xs
    laterMember (BeforeHere after) = There after
    laterMember (BeforeThere later) = There (laterMember later)
