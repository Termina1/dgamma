module DGamma.CP5L3R15CrossedRootRank

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14VoidKeyProtocol
import Data.List.Elem
import Data.Maybe
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The common protocol ranks the actual root component at zero.
public export
0 l3r15CrossedRootRank : (rank : Nat ** registrationRank l3r14CrossedProtocol (l3r7FixtureComponent 0) = Just rank)
l3r15CrossedRootRank = (0 ** Refl)
