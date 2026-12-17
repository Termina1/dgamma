module DGamma.L2R18ProducedFixtures

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R3Attached
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R9OrdinalScan
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16ProductionBridge
import DGamma.L2R18ForcedPhases
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Equality.Core
import Decidable.Decidable

%default total
%unbound_implicits off

||| All four fixture phases from the same general producer, without
||| importing the earlier constructor-built anchorPhase.
public export
0 anchorProducedPhases : (crossed, firstRoot : Bool) ->
  ForcedRootPhase Nat Bool Unit String (\key => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries)
    (researchAvailability (anchorTrail crossed))
    (MkRootCatalogEntry (if firstRoot then (if crossed then 6 else 7) else 8)
      (if firstRoot then 4 else 5) (anchorComponent firstRoot))
anchorProducedPhases False True = produceForcedRootPhases (fst fixtureDictionaries) (snd fixtureDictionaries)
  (researchAvailability (anchorTrail False)) Refl (MkRootCatalogEntry 7 4 (anchorComponent True)) Here (KeyForces Here Refl)
anchorProducedPhases False False = produceForcedRootPhases (fst fixtureDictionaries) (snd fixtureDictionaries)
  (researchAvailability (anchorTrail False)) Refl (MkRootCatalogEntry 8 5 (anchorComponent False)) (There Here) (KeyForces (There Here) Refl)
anchorProducedPhases True True = produceForcedRootPhases (fst fixtureDictionaries) (snd fixtureDictionaries)
  (researchAvailability (anchorTrail True)) Refl (MkRootCatalogEntry 6 4 (anchorComponent True)) Here (KeyForces Here Refl)
anchorProducedPhases True False = produceForcedRootPhases (fst fixtureDictionaries) (snd fixtureDictionaries)
  (researchAvailability (anchorTrail True)) Refl (MkRootCatalogEntry 8 5 (anchorComponent False)) (There Here) (KeyForces (There Here) Refl)

||| Check both native release cuts in each word against the phases actually
||| returned by the producer. No reduction of an opaque proof body is needed.
export
0 anchorProducedCutAgreement : (crossed, firstRoot : Bool) ->
  transitionCount (phasePrefix (anchorProducedPhases crossed firstRoot)) +
  transitionCount (phaseCore (anchorProducedPhases crossed firstRoot)) = (if firstRoot then 4 else 6)
anchorProducedCutAgreement False True = endAgrees (anchorProducedPhases False True) Refl
  where
    0 endAgrees : {trace : Transitions (anchorState 0) (anchorState 9)} ->
      {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace} ->
      {entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)} ->
      {cut : Nat} ->
      (phase : ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) trail entry) ->
      (0 found : anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail (catalogOrdinal entry) = Just cut) ->
      transitionCount (phasePrefix phase) + transitionCount (phaseCore phase) = cut
    endAgrees phase found =
      trans (cong (transitionCount (phasePrefix phase) +) (phaseReleaseEndsCore phase))
        (injective (trans (sym (phaseAnchorEquation phase)) found))
anchorProducedCutAgreement False False =
  trans (cong (transitionCount (phasePrefix (anchorProducedPhases False False)) +)
    (phaseReleaseEndsCore (anchorProducedPhases False False)))
    (injective (sym (phaseAnchorEquation (anchorProducedPhases False False))))
anchorProducedCutAgreement True True =
  trans (cong (transitionCount (phasePrefix (anchorProducedPhases True True)) +)
    (phaseReleaseEndsCore (anchorProducedPhases True True)))
    (injective (sym (phaseAnchorEquation (anchorProducedPhases True True))))
anchorProducedCutAgreement True False =
  trans (cong (transitionCount (phasePrefix (anchorProducedPhases True False)) +)
    (phaseReleaseEndsCore (anchorProducedPhases True False)))
    (injective (sym (phaseAnchorEquation (anchorProducedPhases True False))))
