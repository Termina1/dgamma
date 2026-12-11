module DGamma.R232Cut16Named

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroEndpoint
import DGamma.R222R221NominalIntegration
import DGamma.R231Cut16Sanction
import DGamma.R231Cut16Geometry
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the new higher-order interface at the admitted clipped source.
||| The contradiction reads the actual selections from the hypothetical result.
export
0 cut16RejectsOpaqueProducer : Not RenamedMacroSourceProducerObligation
cut16RejectsOpaqueProducer producer =
  elimRenamedMacroSourceProducer {answer = Void}
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r174ProvisionProtocol r213PairSwap
    (licensedTrace r213PairPlan) cut16NominalDecomposition r214bPairBundle r213PairUnique cut16Safety producer
    (\finished, reached, blocks, rightIn, leftIn, rho, pi, bundle, kernel, layout =>
      cut16LayoutKernelImpossible {finished} {reached}
        {reachedRight = decomposedBlock blocks 0 rightIn}
        {reachedLeft = decomposedBlock blocks 4 leftIn} rho pi bundle kernel layout)
