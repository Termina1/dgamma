module DGamma.L2R30CertifiedTerminal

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
import DGamma.L2R30ReachedBA
import DGamma.L2R30ReachedPhases
import DGamma.L2R30LicensedBraid
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30ReleaseRoutes
import DGamma.CP4RuntimeBindings
import DGamma.L2R29LinkedSiblingRun
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.L2R3AttachedGap
import DGamma.L2R3Attached
import DGamma.L2R21Grammar
import DGamma.L2R21Episode
import DGamma.L2R7PlacedCoverage
import DGamma.L2R21GroupTerminal
import DGamma.L2R28InternalObservations
import DGamma.L2R18NativePassage
import DGamma.L2R19PrefixPhases
import DGamma.L2R10PhaseScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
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

||| One actual trace, one run-indexed availability trail. All specialized
||| license, phase and grammar fields refer to these exact indices.
public export
record PlacedLicensedTerminal (final : SystemState Nat Bool (\k => Unit) Unit String)
  (run : Transitions (registeredState 0) final) where
  constructor MkPlacedLicensedTerminal
  terminalTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\k => Unit) run
  0 terminalDiscipline : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) run
  0 terminalActorActive : supportedActiveAt @{fst fixtureDictionaries} 0 final = True
  0 terminalPhase4 : ForcedRootPhase Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    terminalTrail (MkRootCatalogEntry 10 4 (anchorComponent True))
  0 terminalPhase5 : ForcedRootPhase Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    terminalTrail (MkRootCatalogEntry 11 5 (anchorComponent False))
  0 terminalPlaced : PlacedBundle Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) terminalTrail 10
  0 terminalRoot4 : DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run (OInsert 4 Root (anchorComponent True)) 10
  0 terminalRoot5 : DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) run (OInsert 5 Root (anchorComponent False)) 11
