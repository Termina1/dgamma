module DGamma.L2R33ReachedCapital

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R27License
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30LicensedBraid
import DGamma.L2R30CertifiedTerminal
import DGamma.L2R32LicensedPlacement
import DGamma.L2R32LicensedWhole
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R33EndpointRelation
import DGamma.L2R33OriginalOrder
import DGamma.L2R33ReachedEndpoint
import DGamma.L2R33ReachedRegistration
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Additional frozen production fields, R32's whole phases and actual
||| PlacedBundle on one unextended run. Block fields are deliberately absent.
public export
record ReachedScheduleCapital (final : SystemState Nat Bool (\key => Unit) Unit String)
  (run : Transitions (registeredState 0) final) where
  constructor MkReachedScheduleCapital
  0 reachedSameInputs : SameExternalOrchestration (fst fixtureDictionaries) registeredRun run
  0 reachedOriginalDiscipline : RegistrationDiscipline registeredProtocol (fst fixtureDictionaries) registeredRun
  0 reachedLinearizes : LinearizesSupport Nat Bool Unit String (\k => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredState 12) [0,4,5]
  0 reachedPlacement : DGamma.CP3.CanonicalInputPlacement Nat Bool Unit String (\k => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredState 12) [0,4,5] registeredRun run
  reachedEndpoint : CanonicalEndpointRelation Nat Bool Unit String (\k => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredState 12) final
  0 reachedNamesNone : endpointWithdrawnNames reachedEndpoint = []
  0 reachedGenerationsNone : endpointWithdrawnGenerations reachedEndpoint = []
  reachedTree : CanonicalRegistrationCorrespondence registeredRun run (endpointWithdrawnGenerations reachedEndpoint)
  0 reachedTerminal : PlacedLicensedTerminal final run
  0 reachedWhole : QuietPrefixReachedPhases Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    [(4, anchorComponent True), (5, anchorComponent False)] run 10
