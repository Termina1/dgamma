module DGamma.R222R221NominalIntegration

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockFields
import DGamma.R221BAInvariantFinal
import DGamma.R174O17ProvisionProtocol
import DGamma.Section3Example
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Nominal reached decomposition only. Uses previously checked fields on
||| the exact returned BA; no second trajectory or counterexample is built.
export
0 r222ReachedNominalDecomposition : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) [0,4] (licensedTrace (snd r220BAPlan))
r222ReachedNominalDecomposition = MkActorBlockDecomposition r221BABlockFor
  r221BABlocksOrdered r221BABlockRangesDisjoint r221BALifecycleCoverage
