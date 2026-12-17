module DGamma.L2R28InternalPhases

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27License
import DGamma.L2R6Iteration
import DGamma.L2R27Source
import DGamma.L2R28InternalSchedules
import DGamma.L2R28InternalObservations
import DGamma.L2R18NativePassage
import DGamma.L2R19PrefixPhases
import DGamma.L2R10PhaseScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Anchors
import DGamma.L2R5RootCatalog
import DGamma.L2R3ForcedClosure
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorNative
import DGamma.L2R19PrefixFixtures
import DGamma.L2R11WordInventory
import Data.Bool
import Data.DPair
import Data.List.Quantifiers
import Decidable.Decidable
import Decidable.Equality.Core
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact prefix observations for the genuinely reordered whole run,
||| including the generated births and both checked iterator decisions.
export
0 regroupedPhaseChecks : prefixPhasesCheck (fst fixtureDictionaries) (snd fixtureDictionaries)
  (controlScheduleTrail True) (controlScheduleTrail True) = True
regroupedPhaseChecks = Refl

export
0 regroupedPhases : (entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 (controlScheduleTrail True))) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleTrail True) (catalogOrdinal entry)) ->
  ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (controlScheduleTrail True) entry
regroupedPhases = prefixTestsProduceForcedFamily (fst fixtureDictionaries) (snd fixtureDictionaries)
  (controlScheduleTrail True) (controlScheduleTrail True) NoTransitions Refl regroupedPhaseChecks

||| Both members' phase witnesses are exercised, not merely quantified.
export
0 regroupedActualPhases :
  (ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (controlScheduleTrail True) (MkRootCatalogEntry 10 4 (anchorComponent True)),
   ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (controlScheduleTrail True) (MkRootCatalogEntry 11 5 (anchorComponent False)))
regroupedActualPhases =
  (regroupedPhases (MkRootCatalogEntry 10 4 (anchorComponent True))
    (replace {p = Elem (MkRootCatalogEntry 10 4 (anchorComponent True))} (sym (fst regroupedProfile)) (There Here))
    (KeyForces {ordinal = 10} (There Here) Refl),
   regroupedPhases (MkRootCatalogEntry 11 5 (anchorComponent False))
    (replace {p = Elem (MkRootCatalogEntry 11 5 (anchorComponent False))} (sym (fst regroupedProfile)) (There (There Here)))
    (KeyForces {ordinal = 11} (There (There Here)) Refl))
