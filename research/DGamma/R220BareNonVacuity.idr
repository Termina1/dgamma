module DGamma.R220BareNonVacuity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5Theorem73BareInputs
import DGamma.Effects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

export
0 pairSameRoots : SameExternalOrchestration pairNames pairAB pairBA
pairSameRoots = r220LiteralSameInputs

||| H1 and H2 are meaningful on the original R214/R220 pair, even though
||| they cannot replace birth-compatible matching in the general theorem.
export
0 pairABRegistrationsTaken : RegistrationsTaken r174ProvisionProtocol pairNames pairAB
pairABRegistrationsTaken = Refl

export
0 pairBARegistrationsTaken : RegistrationsTaken r174ProvisionProtocol pairNames pairBA
pairBARegistrationsTaken = Refl

private
0 wordAB : generatedControlNameWord id pairNames pairAB = [(False, 5), (True, 5), (False, 1), (True, 1)]
wordAB = Refl

private
0 wordBA : generatedControlNameWord id pairNames pairBA = [(False, 1), (True, 1), (False, 5), (True, 5)]
wordBA = Refl

private
0 exchangeBlocks : {0 a : Type} -> {x, y, z, w : a} -> Permutation [x, y, z, w] [z, w, x, y]
exchangeBlocks = PermutationStep (SwapThere SwapHere) $
  PermutationStep SwapHere $
  PermutationStep (SwapThere (SwapThere SwapHere)) $
  PermutationStep (SwapThere SwapHere) PermutationDone

export
0 pairSameGeneratedUnderIdentity : SameGeneratedOrchestrationUnder identityNameBijection pairNames pairAB pairBA
pairSameGeneratedUnderIdentity = replace
  {p = \xs => Permutation xs (generatedControlNameWord id pairNames pairBA)} (sym wordAB)
  (replace {p = Permutation [(False, 5), (True, 5), (False, 1), (True, 1)]} (sym wordBA) exchangeBlocks)
