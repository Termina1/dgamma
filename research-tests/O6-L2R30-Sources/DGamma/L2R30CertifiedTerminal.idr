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

||| Joint assembly from the same four replayed native equations. This is a
||| consumer, not a way to coerce certificates between traces.
export
0 baTerminalWithActive : {middle, final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (0 early : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 2) (baCut 0) = Just (ORemoveTag, baCut 1)) ->
  (0 late : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 1) (baCut 1) = Just (ORemoveTag, baCut 2)) ->
  (0 birth4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 4 Root (anchorComponent True)) (baCut 2) = Just (OInsertTag, middle)) ->
  (0 birth5 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert 5 Root (anchorComponent False)) middle = Just (OInsertTag, final)) ->
  (0 active : supportedActiveAt @{fst fixtureDictionaries} 0 final = True) ->
  PlacedLicensedTerminal final (baRun early late birth4 birth5)
baTerminalWithActive early late birth4 birth5 active =
  MkPlacedLicensedTerminal (baStitchedTrail early late birth4 birth5) (baDiscipline early late birth4 birth5) active
    (fst (baBothPhases early late birth4 birth5)) (snd (baBothPhases early late birth4 birth5))
    (baPlaced early late birth4 birth5 active)
    (fst (baProductionCoverage early late birth4 birth5 active)) (snd (baProductionCoverage early late birth4 birth5 active))

||| Read the checked equations of this particular replay-built route and
||| obtain end activity from its actual connected snapshot path.
export
0 certifyReachedLicensedRoute : {final : SystemState Nat Bool (\k => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  (0 braid : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 (controlScheduleRun False) (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))) ->
  PlacedLicensedTerminal final (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))
certifyReachedLicensedRoute {final} route braid =
  onReleaseHead {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} (terminalOf final) route
    (\early, afterB => onReleaseHead {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} (\tail => terminalOf final (ReleaseStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = (registry (controlScheduleState False 1))} 2 early tail)) afterB
      (\late, afterA => onReleaseBoundary {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} (\tail => terminalOf final (ReleaseStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = (registry (controlScheduleState False 1))} 2 early (ReleaseStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = (deleteBinding @{fst fixtureDictionaries} 2 (registry (controlScheduleState False 1)))} 1 late tail))) afterA
        (\roots => onRootHead {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} (\tail => terminalOf final (ReleaseStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = (registry (controlScheduleState False 1))} 2 early (ReleaseStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = (deleteBinding @{fst fixtureDictionaries} 2 (registry (controlScheduleState False 1)))} 1 late (ReleasesDone {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} tail)))) roots
          (\middle, birth4, rest => onRootHead {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} (\tail => terminalOf final (ReleaseStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = (registry (controlScheduleState False 1))} 2 early (ReleaseStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = (deleteBinding @{fst fixtureDictionaries} 2 (registry (controlScheduleState False 1)))} 1 late (ReleasesDone {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} (RootStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = baCut 2} 4 (anchorComponent True) birth4 tail))))) rest
            (\second, birth5, done => onRootsEnd {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} (\end, tail => terminalOf end
              (ReleaseStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = (registry (controlScheduleState False 1))} 2 early (ReleaseStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = (deleteBinding @{fst fixtureDictionaries} 2 (registry (controlScheduleState False 1)))} 1 late (ReleasesDone {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} (RootStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = baCut 2} 4 (anchorComponent True) birth4 (RootStep {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {source = middle} 5 (anchorComponent False) birth5 tail)))))) done (baTerminalWithActive early late birth4 birth5)))))) active
  where
    0 terminalOf : (end : SystemState Nat Bool (\k => Unit) Unit String) ->
      ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1)) [2,1] [(4, anchorComponent True), (5, anchorComponent False)] end -> Type
    terminalOf end actual = (0 quiet : supportedActiveAt @{fst fixtureDictionaries} 0 end = True) ->
      PlacedLicensedTerminal end (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace actual))
    0 active : supportedActiveAt @{fst fixtureDictionaries} 0 final = True
    active = trans (sym (activeByExtensional {first = controlScheduleState False 5} {last = final} (fst fixtureDictionaries) 0
      (snapshotIntoExtensional (fst fixtureDictionaries) (controlScheduleState False 5) final (braidSnapshot braid)))) Refl

||| CLOSED jointly certified application: the result of the finite
||| scheduler, not of a second B-then-A trace constructor. No equality of
||| proof-carrying endpoints or discipline casts are used.
export
0 certifiedLicensedTerminal : (destination : SystemState Nat Bool (\k => Unit) Unit String **
  run : Transitions (registeredState 0) destination **
  (ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 (controlScheduleRun False) run,
   PlacedLicensedTerminal destination run))
certifiedLicensedTerminal = case deferredLicensed of
  (destination ** route ** braid) =>
    (destination ** appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route) **
      (braid, certifyReachedLicensedRoute route braid))
