module DGamma.CP5L3R31ForwardBirthDemand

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
import DGamma.CP5L3R31ForwardResident
import DGamma.CP5L3R31InputResidentRosters
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Fulfill the forward R18 demand at the exact accepted R21 input. Both
||| final rosters come from its own tree, and its own raw forward image
||| selects the peer. The member proof covers every generated live query.
public export
0 l3r31ForwardBirthDemand : L3R18ResidentBirthDemand l3r14CrossedProtocol
  (l3r21RetainedCursor False) (l3r21RetainedCursor True)
  (leftFinalGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)))
  (rightFinalGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)))
  (leftDeletedGenerations (generatedRegistrationTree (DPair.fst l3r21SameInputs)))
  (renameForward (currentNameBijection (endpointRenaming (DPair.fst l3r21SameInputs))))
l3r31ForwardBirthDemand = serve (DPair.fst l3r21SameInputs) (snd (DPair.snd l3r21SameInputs))
  where
    0 serve : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))) ->
      (0 rawExact : currentNameBijection (endpointRenaming inputs) = fst l3r21FixedMaps) ->
      L3R18ResidentBirthDemand l3r14CrossedProtocol
      (l3r21RetainedCursor False) (l3r21RetainedCursor True)
      (leftFinalGenerations (generatedRegistrationTree inputs))
      (rightFinalGenerations (generatedRegistrationTree inputs))
      (leftDeletedGenerations (generatedRegistrationTree inputs))
      (renameForward (currentNameBijection (endpointRenaming inputs)))
    serve inputs rawExact actor site parent cell current found generated _ =
      attach (l3r31DemandCoordinates False actor site parent cell
        (trans (sym (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} actor) actualL)) current)
        found generated)
      where
        0 actualL : leftFinalGenerations (generatedRegistrationTree inputs) =
          l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)
        actualL = fst (l3r31InputResidentRosters inputs)

        0 actualR : rightFinalGenerations (generatedRegistrationTree inputs) =
          l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)
        actualR = snd (l3r31InputResidentRosters inputs)

        MatchAt : RegistrationGeneration Nat -> Type
        MatchAt stamp = L3R18MatchedResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor False) (l3r21RetainedCursor True)
          (leftFinalGenerations (generatedRegistrationTree inputs))
          (rightFinalGenerations (generatedRegistrationTree inputs))
          (generationName stamp) (renameForward (currentNameBijection (endpointRenaming inputs))
            (generationName stamp)) (generationBirthOrdinal stamp)

        0 literal : MatchAt (MkRegistrationGeneration 1 3)
        literal = replace {p = \peer => L3R18MatchedResidentBirth l3r14CrossedProtocol
          (l3r21RetainedCursor False) (l3r21RetainedCursor True)
          (leftFinalGenerations (generatedRegistrationTree inputs))
          (rightFinalGenerations (generatedRegistrationTree inputs)) 1 peer 3}
          (sym (cong (\raw => renameForward raw 1) rawExact))
          (replace {p = \right => L3R18MatchedResidentBirth l3r14CrossedProtocol
            (l3r21RetainedCursor False) (l3r21RetainedCursor True)
            (leftFinalGenerations (generatedRegistrationTree inputs)) right 1 2 3} (sym actualR)
            (replace {p = \left => L3R18MatchedResidentBirth l3r14CrossedProtocol
              (l3r21RetainedCursor False) (l3r21RetainedCursor True) left
              (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)) 1 2 3}
              (sym actualL) l3r31ForwardResident))

        0 attach : MkRegistrationGeneration actor site = MkRegistrationGeneration 1 3 ->
          MatchAt (MkRegistrationGeneration actor site)
        attach stampExact = replace {p = MatchAt} (sym stampExact) literal
