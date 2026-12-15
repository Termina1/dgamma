module DGamma.CP5L3R33RootRanks

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14RankGraphEdge
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14VoidKeyProtocol
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Literal ranks of the two shared external root components in R14's host.
public export
0 l3r33RootRanks :
  ((rank : Nat ** registrationRank l3r14CrossedProtocol (l3r7FixtureComponent 1) = Just rank),
   (rank : Nat ** registrationRank l3r14CrossedProtocol (l3r7FixtureComponent 2) = Just rank))
l3r33RootRanks = ((1 ** Refl), (1 ** Refl))
