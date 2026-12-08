module DGamma.R216NativeAnchorPassage

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP5R216NativeReplayOrder
import DGamma.CP5R216ForwardRelease
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R216NativeReleaseFixture
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Same real 18-edge licensed source: cross only root Remove6 and Begin0
||| at 9/10. This is one checked O/A diamond and reconstructed suffix, not
||| a whole-block crossing or a claimed canonical schedule.
export
0 r216NativePassage :
  (finalState : SystemState Nat ToyKey ToyValue ToyRuntime String **
   reached : Transitions (r213PairCut 0) finalState **
   path : FiniteAdjacentSwapDerivation Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
     (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan) reached **
   (RemovalOrderReplay path,
    AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) reached,
    SameExternalOrchestration (the (DecEq Nat) %search) (licensedTrace r213PairPlan) reached))
r216NativePassage =
  case o19ControlActivationReplay (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r174ProvisionProtocol
    (licensedTrace r213PairPlan) earlier originalRemove originalBegin later Refl r214bPairBundle
    LocalRemove Refl (PaperBeginStep Refl Refl) (\same => case same of Refl impossible) of
    (fiber ** diamond ** (result, _, _)) =>
      (replayedFinal result ** swappedTrace result **
        FiniteAdjacentSwapStep (licensedTrace r213PairPlan) earlier originalRemove originalBegin later
          (AdjacentOrchestrationActivation originalRemove originalBegin (PaperRemoveStep Refl) (PaperBeginStep Refl Refl))
          diamond result (swappedTrace result) FiniteAdjacentSwapDone **
        (RemovalReplayStep (Right (\child, same => case same of Refl impossible)) RemovalReplayEnd,
         replayAligned (swappedPremises result), swappedSameExternalInputs result))
  where
    originalRemove : Transition (r213PairCut 9) (r213PairCut 10)
    originalRemove = Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORemove 6) ORemoveTag Refl
    originalBegin : Transition (r213PairCut 10) (r213PairCut 11)
    originalBegin = Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LBegin 0) LBeginTag Refl
    earlier : Transitions (r213PairCut 0) (r213PairCut 9)
    earlier = appendTransitions (licensedTrace r213PairPrefix)
      (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LBegin 4) LBeginTag Refl)
        (appendTransitions (licensedTrace r213PairLeftCore)
          (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (OInsert 6 Root providerComponent) OInsertTag Refl)
            (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORetire 6) ORetireTag Refl) NoTransitions))))
    later : Transitions (r213PairCut 11) (r213PairCut 18)
    later = appendTransitions (licensedTrace r213PairRightCore) (licensedTrace r213PairRightTail)

||| Both actually retained releases on the produced, nonidentity replay.
||| No target location, generation lookup at end, or ordering is supplied.
export
0 r216NativePassageRetainsPair :
  (finalState : SystemState Nat ToyKey ToyValue ToyRuntime String **
   reached : Transitions (r213PairCut 0) finalState **
   path : FiniteAdjacentSwapDerivation Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
     (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan) reached **
   l : LocatedActionOccurrence (ORemove (the Nat 5)) reached **
   r : LocatedActionOccurrence (ORemove (the Nat 1)) reached **
   (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence path) l) = 6,
    locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence path) r) = 14,
    LT (locatedActionOrdinal l) (locatedActionOrdinal r)))
r216NativePassageRetainsPair =
  case r216NativePassage of
    (finalState ** reached ** path ** (admitted, _, _)) => case r216ExactLeftRemove of
      (leftHit ** leftAt) => case r216ExactRightRemove of
        (rightHit ** rightAt) => case forwardOrderedRemovePair path admitted leftHit rightHit
          (replace {p = \n => LT n (locatedActionOrdinal rightHit)} (sym leftAt)
            (replace {p = LT 6} (sym rightAt) (the (LT 6 14) %search))) of
          (movedLeft ** movedRight ** (firstOrigin, secondOrigin, ordered)) =>
            (finalState ** reached ** path ** movedLeft ** movedRight **
              (trans firstOrigin leftAt, trans secondOrigin rightAt, ordered))
