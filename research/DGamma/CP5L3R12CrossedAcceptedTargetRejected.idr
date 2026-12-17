module DGamma.CP5L3R12CrossedAcceptedTargetRejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedFixedTargetRejected
import DGamma.CP5L3R12CrossedSameInputs
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The original-endpoint target at the produced CP3 inputs and their fixed
||| name map is impossible. This does not decide reachability of the full
||| O21 telescope: in particular A9 and canonical capitals are not given.
public export
0 l3r12CrossedAcceptedTargetRejected : (sideL, sideR : Bool) ->
  SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (generatedRegistrationTree (DPair.fst (l3r12CrossedSameInputs sideL sideR)))
    (currentNameBijection (endpointRenaming (DPair.fst (l3r12CrossedSameInputs sideL sideR)))) -> Void
l3r12CrossedAcceptedTargetRejected sideL sideR target = rejectObserved (l3r12CrossedSameInputs sideL sideR) target
  where
    0 rejectObserved :
      (observed : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR))) **
        (generatedGenerationBijection inputs = snd l3r7SiblingRenamings,
         currentNameBijection (endpointRenaming inputs) = fst l3r7SiblingRenamings))) ->
      SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (generatedRegistrationTree (DPair.fst observed))
        (currentNameBijection (endpointRenaming (DPair.fst observed))) -> Void
    rejectObserved (inputs ** (generationMap, fixedName)) endpoint =
      l3r11CrossedFixedTargetRejected sideL sideR (generatedRegistrationTree inputs)
        (replace {p = SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
          (the (DecEq Nat) %search) (the (DecEq Void) %search) (generatedRegistrationTree inputs)} fixedName endpoint)
