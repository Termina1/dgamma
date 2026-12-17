module DGamma.R248ActualABRetirements

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R240SealedHead
import DGamma.R247ControlPhase
import DGamma.CP4DeletionGenerationScan
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5RawClosingRankSpike
import DGamma.R221PhysicalOccurrence
import DGamma.R221BABlockShape
import DGamma.R248GeneratedRetirementFromHit
import DGamma.R248ToyControlRead
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Two genuine ordered AB retirements. Their physical ordinals and
||| independent scanned generations are retained for the A9 test.
public export
0 r248ActualABRetirements :
  ((first : LocatedGeneratedOrchestration Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (licensedTrace r213PairPlan) **
    (generatedRemoval first = False, locatedActionOrdinal (generatedOccurrence first) = 4, generatedCurrent first = MkRegistrationGeneration 5 3)),
   (second : LocatedGeneratedOrchestration Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (licensedTrace r213PairPlan) **
    (generatedRemoval second = False, locatedActionOrdinal (generatedOccurrence second) = 12, generatedCurrent second = MkRegistrationGeneration 1 11)))
r248ActualABRetirements =
  (certify 5 4 4 3
     (MkLocatedActionOccurrence (r213PairCut 4) (r213PairCut 5)
       (fst (snd (r221SplitNative 4 (licensedTrace r213PairPlan))))
       (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORetire 5) ORetireTag Refl)
       (fst (snd (snd (r221SplitNative 5 (licensedTrace r213PairPlan))))) Refl Refl ** Refl) Refl Refl,
   certify 1 0 12 11
     (MkLocatedActionOccurrence (r213PairCut 12) (r213PairCut 13)
       (fst (snd (r221SplitNative 12 (licensedTrace r213PairPlan))))
       (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORetire 1) ORetireTag Refl)
       (fst (snd (snd (r221SplitNative 13 (licensedTrace r213PairPlan))))) Refl Refl ** Refl) Refl Refl)
  where
    0 certify : (child, parent, ordinal, birth : Nat) ->
      (located : (hit : LocatedActionOccurrence (ORetire child) (licensedTrace r213PairPlan) ** locatedActionOrdinal hit = ordinal)) ->
      lookupFiber @{the (DecEq Nat) %search} child (registry (actionBeforeState (fst located))) = Just (freshFiber providerComponent (ChildOf parent)) ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} child
        (scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (beforeActionOccurrence (fst located)))) =
        Just (MkRegistrationGeneration child birth) ->
      (packet : LocatedGeneratedOrchestration Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (licensedTrace r213PairPlan) **
        (generatedRemoval packet = False, locatedActionOrdinal (generatedOccurrence packet) = ordinal,
         generatedCurrent packet = MkRegistrationGeneration child birth))
    certify child parent ordinal birth (hit ** at) rowFound current =
      case r248GeneratedRetirementFromHit (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedAlignment r213PairPlan)
        Refl child parent hit (freshFiber providerComponent (ChildOf parent)) rowFound Refl of
        (packet ** (kind, point, scanned)) => (packet ** (kind, trans point at, justInjective (trans (sym scanned) current)))
