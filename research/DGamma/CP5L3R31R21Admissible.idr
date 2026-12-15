module DGamma.CP5L3R31R21Admissible

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R21A9AtInputs
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R31FixedBirthAtR21
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Simultaneous admissibility of the two proposed extra premises, at the
||| same nonidentity input. A9 is the independently produced R21 witness,
||| not inferred from the fixed-birth evidence. No schedule result is read.
public export
0 l3r31R21Admissible :
  ( L3R18FixedBirthEvidence l3r14CrossedProtocol (DPair.fst l3r21SameInputs),
    GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
      (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))
      (generatedGenerationBijection (DPair.fst l3r21SameInputs)),
    renameForward (currentNameBijection (endpointRenaming (DPair.fst l3r21SameInputs))) 1 = 2,
    renameBackward (currentNameBijection (endpointRenaming (DPair.fst l3r21SameInputs))) 2 = 1,
    generationForward (generatedGenerationBijection (DPair.fst l3r21SameInputs)) (MkRegistrationGeneration 1 3) =
      MkRegistrationGeneration 2 5,
    generationBackward (generatedGenerationBijection (DPair.fst l3r21SameInputs)) (MkRegistrationGeneration 2 5) =
      MkRegistrationGeneration 1 3 )
l3r31R21Admissible =
  ( l3r31FixedBirthAtR21, l3r21A9AtInputs,
    cong (\raw => renameForward raw 1) (snd (DPair.snd l3r21SameInputs)),
    cong (\raw => renameBackward raw 2) (snd (DPair.snd l3r21SameInputs)),
    cong (\hist => generationForward hist (MkRegistrationGeneration 1 3)) (fst (DPair.snd l3r21SameInputs)),
    cong (\hist => generationBackward hist (MkRegistrationGeneration 2 5)) (fst (DPair.snd l3r21SameInputs)) )
