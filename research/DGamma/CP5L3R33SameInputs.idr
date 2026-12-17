module DGamma.CP5L3R33SameInputs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21CurrentFromRosters
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33ExternalPair
import DGamma.CP5L3R33IdentityTree
import DGamma.CP5L3R33RetiredFork
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine identity history and current-map input, with both exact live
||| environments from the input's own native registration correspondence.
public export
0 l3r33SameInputs :
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork) **
    (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
     currentNameBijection (endpointRenaming inputs) = identityNameBijection,
     leftFinalGenerations (generatedRegistrationTree inputs) = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)],
     rightFinalGenerations (generatedRegistrationTree inputs) = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]))
l3r33SameInputs = case l3r33IdentityTree of
  (tree ** (haveL, haveR, _, _)) => case l3r33ExternalPair of
    (external, roots) => build tree haveL haveR external roots
  where
    rows : GenerationEnvironment Nat
    rows = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]

    0 build : {leftFirst, leftEnd, rightFirst, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
      {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
      (tree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) identityRegistrationGenerationBijection left right) ->
      (0 haveL : leftFinalGenerations tree = rows) -> (0 haveR : rightFinalGenerations tree = rows) ->
      SameExternalOrchestration (the (DecEq Nat) %search) left right ->
      ExternalRootBirthCorrespondence identityRegistrationGenerationBijection 0 left 0 right ->
      (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search) left right **
        (generatedGenerationBijection inputs = identityRegistrationGenerationBijection,
         currentNameBijection (endpointRenaming inputs) = identityNameBijection,
         leftFinalGenerations (generatedRegistrationTree inputs) = rows,
         rightFinalGenerations (generatedRegistrationTree inputs) = rows))
    build tree haveL haveR external roots =
      case l3r21CurrentFromRosters {keyEq = the (DecEq Void) %search} tree identityNameBijection haveL haveR
        (\_, _, _, _ => Refl) (\_, _, _, _ => Refl) (\actor, stamp, found => (stamp ** (Refl, found)))
        (\actor, stamp, found => (stamp ** (Refl, found))) of
          (current ** identity) =>
            (MkSameOrchestrationModuloGenerated identityRegistrationGenerationBijection external roots tree current **
              (Refl, identity, haveL, haveR))
