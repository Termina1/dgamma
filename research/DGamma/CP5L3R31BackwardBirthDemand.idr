module DGamma.CP5L3R31BackwardBirthDemand

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21SameInputs
import DGamma.CP5L3R31DemandCoordinates
import DGamma.CP5L3R31BackwardResident
import DGamma.CP5L3R31InputResidentRosters
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Fulfill the backward R18 demand at the exact accepted R21 input. Both
||| final rosters come from its own tree, and its own raw backward image
||| selects the peer. The member proof covers every generated live query.
public export
0 l3r31BackwardBirthDemand : L3R18ResidentBirthDemand l3r14CrossedProtocol
  (l3r21RetainedCursor True) (l3r21RetainedCursor False)
  (rightFinalGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)))
  (leftFinalGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)))
  (rightDeletedGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)))
  (renameBackward (currentNameBijection (endpointRenaming (DPair.fst l3r21SameInputs))))
l3r31BackwardBirthDemand = serve (DPair.fst l3r21SameInputs) (snd (DPair.snd l3r21SameInputs))
  where
    0 serve : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))) ->
      (0 rawExact : currentNameBijection (endpointRenaming inputs) = fst l3r21FixedMaps) ->
      L3R18ResidentBirthDemand l3r14CrossedProtocol
      (l3r21RetainedCursor True) (l3r21RetainedCursor False)
      (rightFinalGenerations (generatedRegistrationTree inputs))
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (rightDeletedGenerations (generatedRegistrationTree inputs))
      (renameBackward (currentNameBijection (endpointRenaming inputs)))
    serve inputs rawExact actor site parent cell current found generated _ =
      attach (l3r31DemandCoordinates True actor site parent cell
        (trans (sym (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} actor) actualR)) current)
        found generated)
      where
        0 actualR : rightFinalGenerations (generatedRegistrationTree inputs) =
          l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)
        actualR = snd (l3r31InputResidentRosters inputs)

        0 actualL : leftFinalGenerations (generatedRegistrationTree inputs) =
          l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)
        actualL = fst (l3r31InputResidentRosters inputs)

        MatchAt : RegistrationGeneration Nat -> Type
        MatchAt stamp = L3R18MatchedResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor True) (l3r21RetainedCursor False)
          (rightFinalGenerations (generatedRegistrationTree inputs))
          (leftFinalGenerations (generatedRegistrationTree inputs))
          (generationName stamp) (renameBackward (currentNameBijection (endpointRenaming inputs))
            (generationName stamp)) (generationBirthOrdinal stamp)

        0 literal : MatchAt (MkRegistrationGeneration 2 5)
        literal = replace {p = \peer => L3R18MatchedResidentBirth l3r14CrossedProtocol
          (l3r21RetainedCursor True) (l3r21RetainedCursor False)
          (rightFinalGenerations (generatedRegistrationTree inputs))
          (leftFinalGenerations (generatedRegistrationTree inputs)) 2 peer 5}
          (sym (cong (\raw => renameBackward raw 2) rawExact))
          (replace {p = \left => L3R18MatchedResidentBirth l3r14CrossedProtocol
            (l3r21RetainedCursor True) (l3r21RetainedCursor False)
            (rightFinalGenerations (generatedRegistrationTree inputs)) left 2 1 5} (sym actualL)
            (replace {p = \right => L3R18MatchedResidentBirth l3r14CrossedProtocol
              (l3r21RetainedCursor True) (l3r21RetainedCursor False) right
              (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)) 2 1 5}
              (sym actualR) l3r31BackwardResident))

        0 attach : MkRegistrationGeneration actor site = MkRegistrationGeneration 2 5 ->
          MatchAt (MkRegistrationGeneration actor site)
        attach stampExact = replace {p = MatchAt} (sym stampExact) literal
