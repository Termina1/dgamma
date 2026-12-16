module DGamma.CP5L3R21SelectedFixedImages

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20BirthEligibility
import DGamma.CP5L3R21CertifiedResidentHit
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21ResidentCandidate
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedEligibility
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R21SelectResident
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual certified result agrees with the independently stipulated
||| fixed CP3 images in both raw and historical directions on this retained
||| row. Comparing to the fixed maps happens only after selection.
public export
0 l3r21SelectedFixedImages :
  (selected : L3R18BirthCandidate l3r14CrossedProtocol (l3r21RetainedCursor True) **
    ( l3r21SelectResident = Right (L3R18OnlyInPool selected),
      L3R20BirthEligibility [DPair.fst l3r21RetainedEligibility] (l3r21ResidentCandidate False) selected,
      renameForward (currentNameBijection (endpointRenaming (DPair.fst l3r21SameInputs))) 1 = actor selected,
      renameBackward (currentNameBijection (endpointRenaming (DPair.fst l3r21SameInputs))) (actor selected) = 1,
      generationForward (generatedGenerationBijection (DPair.fst l3r21SameInputs)) (MkRegistrationGeneration 1 3) =
        MkRegistrationGeneration (actor selected) (birthSite selected),
      generationBackward (generatedGenerationBijection (DPair.fst l3r21SameInputs))
        (MkRegistrationGeneration (actor selected) (birthSite selected)) = MkRegistrationGeneration 1 3 ))
l3r21SelectedFixedImages = case l3r21CertifiedResidentHit of
  (selected ** (exact, eligible, foundName, foundSite)) =>
    (selected ** (exact, eligible,
      trans (cong (\raw => renameForward raw 1) (snd (DPair.snd l3r21SameInputs))) (sym foundName),
      trans (cong (renameBackward (currentNameBijection (endpointRenaming (DPair.fst l3r21SameInputs)))) foundName)
        (cong (\raw => renameBackward raw 2) (snd (DPair.snd l3r21SameInputs))),
      trans (cong (\history => generationForward history (MkRegistrationGeneration 1 3)) (fst (DPair.snd l3r21SameInputs)))
        (sym (trans (cong (\raw => MkRegistrationGeneration raw (birthSite selected)) foundName)
          (cong (MkRegistrationGeneration 2) foundSite))),
      trans (cong (generationBackward (generatedGenerationBijection (DPair.fst l3r21SameInputs)))
          (trans (cong (\raw => MkRegistrationGeneration raw (birthSite selected)) foundName)
            (cong (MkRegistrationGeneration 2) foundSite)))
        (cong (\history => generationBackward history (MkRegistrationGeneration 2 5)) (fst (DPair.snd l3r21SameInputs)))))
