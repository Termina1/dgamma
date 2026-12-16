module DGamma.CP5L3R30CrossedFixedBirthRejected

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
import DGamma.CP5L3R18MatchedResidentComponents
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.CP5L3R28CrossedSameInputs
import DGamma.CP5L3R28LeftOne
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R30CrossedBirthInputs
import DGamma.CP5L3R30RightTwoMismatch
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The additional R18 premise excludes the very CP3 input used in R29.
||| Demand comes from the live childful left 1@2, not from a confluence result.
public export
0 l3r30CrossedFixedBirthRejected :
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  Not (L3R18FixedBirthEvidence protocol l3r28CrossedSameInputs)
l3r30CrossedFixedBirthRejected _ births = case l3r30CrossedBirthInputs of
  (current, image) => case l3r28LeftOne of
    (cell ** (found, child, _)) => l3r30RightTwoMismatch (trans
      (l3r18MatchedResidentComponents (forwardBirths births 1 2 0 cell current found child
        (l3r11CrossedOneNotVestigial False)))
      (cong (\actor => map fiberComponent
        (lookupFiber @{the (DecEq Nat) %search} actor (registry (DPair.fst l3r28RightReach)))) image))
