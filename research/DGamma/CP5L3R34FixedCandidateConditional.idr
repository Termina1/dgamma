module DGamma.CP5L3R34FixedCandidateConditional

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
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
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R19FixedConfluenceObligation
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33FixedEndpointBlocked
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import DGamma.CP5L3R34ApplyFixedCandidate
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Conditional obstruction, not an unconditional refutation. Only if the
||| actual R33 input admits the full R18 witness does it refute R19 Fixed.
||| The contradiction reads the returned tree and endpoint, independent of A9.
public export
0 l3r34FixedCandidateConditional :
  (0 births : L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst l3r33SameInputs)) ->
  Not L3R19FixedConfluenceObligation
l3r34FixedCandidateConditional births candidate = inspect l3r14CrossedProtocol
  {history = generatedGenerationBijection (DPair.fst l3r33SameInputs)}
  (currentNameBijection (endpointRenaming (DPair.fst l3r33SameInputs)))
  (fst (snd (DPair.snd l3r33SameInputs))) (l3r34ApplyFixedCandidate candidate births)
  where
    0 inspect : (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
      {history : RegistrationGenerationBijection Nat} -> (raw : NameBijection Nat) ->
      (0 rawId : raw = identityNameBijection) ->
      ConfluenceResult Nat Void Unit Void (const Unit) protocol
        (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork) history raw -> Void
    inspect _ _ Refl result = l3r33FixedEndpointBlocked
      (finalRegistrationCorrespondence result) (finalEndpointsEquivalent result)
