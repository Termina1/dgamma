module DGamma.CP5L3R33LengthCandidateRefuted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14RankGraphEdge
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14RankGraph
import DGamma.CP5L3R14CatalogRank
import DGamma.CP5L3R14SignatureRankListed
import DGamma.CP5L3R14StrictIfRanked
import DGamma.CP5L3R14TagFromStep
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R32LengthConfluenceObligation
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33ApplyLengthCandidate
import DGamma.CP5L3R33FixedEndpointBlocked
import DGamma.CP5L3R33RetiredFork
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Refute R32 A05 at the Void-key host. Consume the hypothetical result's
||| own registration tree and own endpoint control, not the input tree.
||| The separate A9-negative certificate is not an antecedent or a dependency.
public export
0 l3r33LengthCandidateRefuted : Not (L3R32LengthConfluenceObligation Nat Void (const Unit) Unit Void)
l3r33LengthCandidateRefuted candidate = inspect l3r14CrossedProtocol (l3r33ApplyLengthCandidate candidate)
  where
    0 inspect : (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
      ConfluenceResult Nat Void Unit Void (const Unit) protocol
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork)
      identityRegistrationGenerationBijection identityNameBijection -> Void
    inspect _ result = l3r33FixedEndpointBlocked (finalRegistrationCorrespondence result) (finalEndpointsEquivalent result)
