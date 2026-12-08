module DGamma.R216OriginalReleaseFixture

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedRetirementTransportSpike
import DGamma.CP5R216NativeRelease
import DGamma.CP5R216OriginalRelease
import DGamma.CP5RawClosingRankSpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R215StableSameInputs
import DGamma.R216NativeReleaseFixture
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinct authentic second anchor: child1 at the removal at 14 belongs
||| to parent0 and its live prefix generation is registration 1@11.
export
0 r216ExactRightPacket :
  (packet : LocatedGeneratedOrchestration Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (licensedTrace r213PairPlan) **
    (generatedRemoval packet = True, generatedActor packet = 1, generatedParent packet = 0,
     fiberComponent (generatedFiber packet) = providerComponent, locatedActionOrdinal (generatedOccurrence packet) = 14,
     generatedCurrent packet = MkRegistrationGeneration 1 11))
r216ExactRightPacket = r216ExactPairPacket 1 0 14 11 r216ExactRightRemove
  (r216LocatedObserved (licensedTrace r213PairPlan) 11 (the (LT 11 18) %search) (OInsert 1 (ChildOf 0) providerComponent) Refl)
