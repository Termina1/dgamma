module DGamma.CP5L3R19SelectedSiblingClaimsExact

import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12FixtureActivations
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18CrossedBirthCandidates
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R18ResolveAncestry
import DGamma.CP5L3R18SelectBirthInPool
import DGamma.CP5L3R19SelectedSiblingClaims
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Only the two pool hits are read back, not an all-birth matching theorem.
public export
0 l3r19SelectedSiblingClaimsExact : l3r19SelectedSiblingClaims = Just [(1, 1), (2, 2)]
l3r19SelectedSiblingClaimsExact = Refl
