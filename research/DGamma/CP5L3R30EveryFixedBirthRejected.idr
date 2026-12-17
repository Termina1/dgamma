module DGamma.CP5L3R30EveryFixedBirthRejected

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOneNotVestigial
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.CP5L3R28LeftOne
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R30InputRosters
import DGamma.CP5L3R30NoMatchedBirth
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| On the exact asymmetric pair, every admissible CP3 input is excluded by
||| the extra R18 fixed-map premise. This is not a refutation of an obligation
||| whose domain already requires the premise.
public export
0 l3r30EveryFixedBirthRejected :
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd l3r28RightReach))) ->
  Not (L3R18FixedBirthEvidence protocol inputs)
l3r30EveryFixedBirthRejected _ inputs births = case l3r30InputRosters inputs of
  (leftLive, rightLive) => case l3r28LeftOne of
    (cell ** (found, child, _)) => l3r30NoMatchedBirth
      (renameForward (currentNameBijection (endpointRenaming inputs)) 1) rightLive
      (forwardBirths births 1 2 0 cell
        (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 1) leftLive)
        found child (l3r11CrossedOneNotVestigial False))
