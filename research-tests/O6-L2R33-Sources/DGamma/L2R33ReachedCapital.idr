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

||| Same real scheduler return; no postulated metadata or support order.
export
0 makeReachedScheduleCapital : {0 final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  (0 braid : ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 1 (controlScheduleRun False)
    (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))) ->
  ReachedScheduleCapital final (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))
makeReachedScheduleCapital {final} route braid = MkReachedScheduleCapital
  (placementExternalInputsSame placement) registeredDiscipline registeredLinearizes
  placement
  (extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredState 12) final (reachedExtensional braid))
  (fst metadata) (snd metadata)
  (replace {p = CanonicalRegistrationCorrespondence registeredRun (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))}
    (sym (snd metadata)) (reachedRegistrationCorrespondence route))
  (certifyReachedLicensedRoute route braid) (licensedWholePhaseAndZero route)
  where
    0 placement : DGamma.CP3.CanonicalInputPlacement Nat Bool Unit String (\k => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredState 12) [0,4,5] registeredRun
      (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))
    placement = licensedALastPlacement [0,4,5] route braid
    0 metadata : (endpointWithdrawnNames (extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries)
      (registeredState 12) final (reachedExtensional braid)) = [],
      endpointWithdrawnGenerations (extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries)
        (registeredState 12) final (reachedExtensional braid)) = [])
    metadata = extensionalWithdrawalLists (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredState 12) final (reachedExtensional braid)

||| Closed consumer of one native producer call. This is intentionally not
||| a CanonicalSchedule: the two supported leaf episodes are not yet present.
export
0 registeredALastProductionCapital :
  (final : SystemState Nat Bool (\key => Unit) Unit String **
   run : Transitions (registeredState 0) final ** ReachedScheduleCapital final run)
registeredALastProductionCapital = case deferredLicensed of
  (final ** route ** braid) =>
    (final ** appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route) ** makeReachedScheduleCapital route braid)
