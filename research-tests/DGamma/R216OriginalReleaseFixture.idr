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

||| Both real forcing heads, observed at their own global cuts. No equality
||| of block segmentation is inferred from this external word.
export
0 r216ExactForcingHeads :
  ((hit : LocatedActionOccurrence (OInsert (the Nat 6) Root providerComponent) (licensedTrace r213PairPlan) ** locatedActionOrdinal hit = 7),
   (hit : LocatedActionOccurrence (OInsert (the Nat 2) Root providerComponent) (licensedTrace r213PairPlan) ** locatedActionOrdinal hit = 15))
r216ExactForcingHeads =
  (r216LocatedObserved (licensedTrace r213PairPlan) 7 (the (LT 7 18) %search) (OInsert 6 Root providerComponent) Refl,
   r216LocatedObserved (licensedTrace r213PairPlan) 15 (the (LT 15 18) %search) (OInsert 2 Root providerComponent) Refl)

export
0 r216ExactForcingOrder :
  (LT (locatedActionOrdinal (generatedOccurrence (fst r216ExactLeftPacket))) (locatedActionOrdinal (fst (fst r216ExactForcingHeads))),
   LT (locatedActionOrdinal (generatedOccurrence (fst r216ExactRightPacket))) (locatedActionOrdinal (fst (snd r216ExactForcingHeads))),
   LT (locatedActionOrdinal (generatedOccurrence (fst r216ExactLeftPacket))) (locatedActionOrdinal (generatedOccurrence (fst r216ExactRightPacket))))
r216ExactForcingOrder =
  (ordered (snd (fst r216ExactForcingHeads)) (packetAt r216ExactLeftPacket) (the (LT 6 7) %search),
   ordered (snd (snd r216ExactForcingHeads)) (packetAt r216ExactRightPacket) (the (LT 14 15) %search),
   ordered (packetAt r216ExactRightPacket) (packetAt r216ExactLeftPacket) (the (LT 6 14) %search))
  where
    0 packetAt : {child, owner, cut, born : Nat} ->
      (witness : (packet : LocatedGeneratedOrchestration Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (licensedTrace r213PairPlan) **
        (generatedRemoval packet = True, generatedActor packet = child, generatedParent packet = owner,
        fiberComponent (generatedFiber packet) = providerComponent, locatedActionOrdinal (generatedOccurrence packet) = cut,
        generatedCurrent packet = MkRegistrationGeneration child born))) ->
      locatedActionOrdinal (generatedOccurrence (fst witness)) = cut
    packetAt (_ ** (_, _, _, _, at, _)) = at
    0 ordered : {a, b, x, y : Nat} -> b = y -> a = x -> LT x y -> LT a b
    ordered Refl Refl smaller = smaller
