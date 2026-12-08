module DGamma.R216NativeReleaseFixture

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
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5RawClosingRankSpike
import Data.Maybe
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R215StableDual
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

export
0 r216MarkedLeft : BlockReleaseAnchor Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  4 (decomposedBlock r213PairDecomposition 4 Here)
r216MarkedLeft = markedBlockRelease (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan) Refl
  [4,0] r215PairActorsUnique (decomposedBlock r213PairDecomposition) 4 Here
  (trans (nativeBlockMarkCorrect [4,0] r215PairActorsUnique (decomposedBlock r213PairDecomposition) 4 Here)
    (cong hasExternalWord (fst r215DualNativeWords)))

export
0 r216MarkedRight : BlockReleaseAnchor Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  0 (decomposedBlock r213PairDecomposition 0 (There Here))
r216MarkedRight = markedBlockRelease (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan) Refl
  [4,0] r215PairActorsUnique (decomposedBlock r213PairDecomposition) 0 (There Here)
  (trans (nativeBlockMarkCorrect [4,0] r215PairActorsUnique (decomposedBlock r213PairDecomposition) 0 (There Here))
    (cong hasExternalWord (snd r215DualNativeWords)))

export
0 r216MarkedPairOrdered :
  LT (locatedActionOrdinal (generatedOccurrence (anchorPacket r216MarkedLeft)))
     (locatedActionOrdinal (generatedOccurrence (anchorPacket r216MarkedRight)))
r216MarkedPairOrdered = anchoredReleasesFollowSupport (licensedTrace r213PairPlan) r213PairDecomposition Here (There Here)
  (BeforeHere Here) r216MarkedLeft r216MarkedRight

||| Select an actual position and authenticate its literal action against the
||| ordinal evaluator. No value-based search, even on repeated labels.
export
0 r216LocatedObserved :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> (trace : Transitions first last) ->
  (i : Nat) -> LT i (transitionCount trace) -> (action : Action name key value world error) ->
  rawClosingActionAt name key world error value i trace = Just action ->
  (hit : LocatedActionOccurrence action trace ** locatedActionOrdinal hit = i)
r216LocatedObserved {name} {key} {world} {error} {value} trace i bounded action observed =
  case o19SelectOrdinal trace i bounded of
    MkO19OccurrenceAt selected (MkLocatedActionOccurrence before after prior step later labelled split) exact =>
      (MkLocatedActionOccurrence before after prior step later
        (trans labelled (justInjective (trans (sym (rawClosingActionAtLocated name key world error value trace selected
          (MkLocatedActionOccurrence before after prior step later labelled split)))
          (trans (cong (\n => rawClosingActionAt name key world error value n trace) exact) observed)))) split ** exact)

export
0 r216ExactLeftRemove :
  (hit : LocatedActionOccurrence (ORemove (the Nat 5)) (licensedTrace r213PairPlan) ** locatedActionOrdinal hit = 6)
r216ExactLeftRemove = r216LocatedObserved (licensedTrace r213PairPlan) 6 (the (LT 6 18) %search) (ORemove 5) Refl

export
0 r216ExactRightRemove :
  (hit : LocatedActionOccurrence (ORemove (the Nat 1)) (licensedTrace r213PairPlan) ** locatedActionOrdinal hit = 14)
r216ExactRightRemove = r216LocatedObserved (licensedTrace r213PairPlan) 14 (the (LT 14 18) %search) (ORemove 1) Refl

export
0 r216ExactPairPacket : (child, owner, cut, born : Nat) ->
  (location : LocatedActionOccurrence (ORemove child) (licensedTrace r213PairPlan) ** locatedActionOrdinal location = cut) ->
  (birth : LocatedActionOccurrence (OInsert child (ChildOf owner) providerComponent) (licensedTrace r213PairPlan) ** locatedActionOrdinal birth = born) ->
  (packet : LocatedGeneratedOrchestration Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (licensedTrace r213PairPlan) **
    (generatedRemoval packet = True, generatedActor packet = child, generatedParent packet = owner,
     fiberComponent (generatedFiber packet) = providerComponent, locatedActionOrdinal (generatedOccurrence packet) = cut,
     generatedCurrent packet = MkRegistrationGeneration child born))
r216ExactPairPacket child owner cut born (hit ** atCut)
  (MkLocatedActionOccurrence before after prior transition later action split ** atBirth) =
    case removalAtKnownChildBirth (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)
      (licensedAlignment r213PairPlan) Refl r213PairUnique child owner providerComponent hit
      (MkLocatedGeneratedRegistration before after prior transition later action split) of
      (packet ** (kind, actor, parent, component, position, stamp)) =>
        (packet ** (kind, actor, parent, component, trans position atCut, trans stamp (cong (MkRegistrationGeneration child) atBirth)))

||| The independently observed left child birth is 5@3. The actual Remove
||| at 6 therefore carries generation 5@3 with parent 4 and its component.
export
0 r216ExactLeftPacket :
  (packet : LocatedGeneratedOrchestration Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (licensedTrace r213PairPlan) **
    (generatedRemoval packet = True, generatedActor packet = 5, generatedParent packet = 4,
     fiberComponent (generatedFiber packet) = providerComponent, locatedActionOrdinal (generatedOccurrence packet) = 6,
     generatedCurrent packet = MkRegistrationGeneration 5 3))
r216ExactLeftPacket = r216ExactPairPacket 5 4 6 3 r216ExactLeftRemove
  (r216LocatedObserved (licensedTrace r213PairPlan) 3 (the (LT 3 18) %search) (OInsert 5 (ChildOf 4) providerComponent) Refl)
