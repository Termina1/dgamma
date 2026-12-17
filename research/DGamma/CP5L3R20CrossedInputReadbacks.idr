module DGamma.CP5L3R20CrossedInputReadbacks

import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R13CrossedAcceptedA9
import DGamma.CP5L3R16CrossedActualA9ForcesStamp
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the actual input record in both directions. The stamped forward
||| row is forced by genuine A9, and the backward row follows by inversion.
||| No part of this readback uses the selected or computed raw map.
public export
0 l3r20CrossedInputReadbacks :
  ( renameForward (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True)))) 1 = 2,
    renameBackward (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True)))) 2 = 1,
    renameForward (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True)))) 2 = 1,
    renameBackward (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs False True)))) 1 = 2,
    generationForward (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))) (MkRegistrationGeneration 1 2) = MkRegistrationGeneration 2 4,
    generationBackward (generatedGenerationBijection (DPair.fst (l3r12CrossedSameInputs False True))) (MkRegistrationGeneration 2 4) = MkRegistrationGeneration 1 2 )
l3r20CrossedInputReadbacks = observe (l3r12CrossedSameInputs False True) l3r13CrossedAcceptedA9
  where
    0 observe :
      (seen : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) **
        (generatedGenerationBijection inputs = snd l3r7SiblingRenamings,
         currentNameBijection (endpointRenaming inputs) = fst l3r7SiblingRenamings))) ->
      GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True)))
        (generatedGenerationBijection (DPair.fst seen)) ->
      ( renameForward (currentNameBijection (endpointRenaming (DPair.fst seen))) 1 = 2,
        renameBackward (currentNameBijection (endpointRenaming (DPair.fst seen))) 2 = 1,
        renameForward (currentNameBijection (endpointRenaming (DPair.fst seen))) 2 = 1,
        renameBackward (currentNameBijection (endpointRenaming (DPair.fst seen))) 1 = 2,
        generationForward (generatedGenerationBijection (DPair.fst seen)) (MkRegistrationGeneration 1 2) = MkRegistrationGeneration 2 4,
        generationBackward (generatedGenerationBijection (DPair.fst seen)) (MkRegistrationGeneration 2 4) = MkRegistrationGeneration 1 2 )
    observe (inputs ** (_, current)) matched =
      (trans (cong (\raw => renameForward raw 1) current) Refl,
       trans (cong (\raw => renameBackward raw 2) current) Refl,
       trans (cong (\raw => renameForward raw 2) current) Refl,
       trans (cong (\raw => renameBackward raw 1) current) Refl,
       exactForward,
       trans (cong (generationBackward (generatedGenerationBijection inputs)) (sym exactForward))
         (generationLeftInverse (generatedGenerationBijection inputs) (MkRegistrationGeneration 1 2)))
      where
        0 exactForward : generationForward (generatedGenerationBijection inputs) (MkRegistrationGeneration 1 2) =
          MkRegistrationGeneration 2 4
        exactForward = l3r16CrossedActualA9ForcesStamp (generatedGenerationBijection inputs) matched
