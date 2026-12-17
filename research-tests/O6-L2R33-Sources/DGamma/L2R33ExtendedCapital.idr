module DGamma.L2R33ExtendedCapital

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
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
import DGamma.L2R33EndpointRelation
import DGamma.L2R33ReachedRegistration
import DGamma.L2R33ReachedCapital
import DGamma.L2R33ActivationFixture
import DGamma.L2R33ActivationReplay
import DGamma.L2R33ReachedActivation
import DGamma.L2R33ActivationLicense
import DGamma.L2R33ActivationObservations
import DGamma.L2R33ActivationPlacement
import DGamma.L2R33BlockObservations
import DGamma.L2R33NativeCoverage
import DGamma.L2R33ParentBlock
import DGamma.L2R33ThreeBlocks
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of these two actual activations' ordered runtime snapshots
||| induces effects/controls agreement, with the original on the left.
0 extendedEndpointsObserved : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (replayed : LeafActivationReplay source) ->
  RegistryExtensional Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries)
    (activationCut 4) (afterFinish5 (leafReplay replayed))
extendedEndpointsObserved (MkLeafActivationReplay extra _ _ _ exact) = snapshotIntoExtensional (fst fixtureDictionaries)
  (activationCut 4) (afterFinish5 extra) (sym exact)

||| A complete, native production schedule, with computed endpoint checks.
||| The checks concern the endpoints of THIS schedule, not a second run.
public export
record ActivatedNativeSchedule where
  constructor MkActivatedNativeSchedule
  quietSchedule : CanonicalSchedule Nat Bool Unit String (\k => Unit) registeredProtocol
    (fst fixtureDictionaries) (snd fixtureDictionaries) extendedRegisteredRun
  0 originalQuiet : quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (activationCut 4) = True
  0 originalHealthy : noFailedFibers (activationCut 4) = True
  0 canonicalQuiet : quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (canonicalFinal quietSchedule) = True
  0 canonicalHealthy : noFailedFibers (canonicalFinal quietSchedule) = True
  0 extendedNoWithdrawnNames : endpointWithdrawnNames (canonicalEndpoint quietSchedule) = []
  0 extendedNoWithdrawnBirths : endpointWithdrawnGenerations (canonicalEndpoint quietSchedule) = []

||| All production fields on the actual original and replayed pair. The
||| pre-extension research certificates are consumed on this SAME route;
||| no old auxiliary iteration is inferred from this distinct construction.
export
0 makeActivatedNativeSchedule : {0 final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (controlScheduleState False 1))
    [2,1] [(4, anchorComponent True), (5, anchorComponent False)] final) ->
  (0 before : ReachedScheduleCapital final (appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route))) ->
  (next : LeafActivationReplay final) -> ActivatedNativeSchedule
makeActivatedNativeSchedule {final} route before next =
  MkActivatedNativeSchedule schedule (fst facts) (fst (snd facts)) (fst (snd (snd facts))) (snd (snd (snd facts)))
    (fst withdrawals) (snd withdrawals)
  where
    0 past : Transitions (registeredState 0) final
    past = appendTransitions prefixThroughSiblingRetirements (releaseRouteTrace route)
    0 extra : LeafActivations final
    extra = leafReplay next
    0 end : SystemState Nat Bool (\key => Unit) Unit String
    end = afterFinish5 extra
    0 full : Transitions (registeredState 0) end
    full = appendTransitions past (activationTrace extra)
    0 inputsAndPlacement : DGamma.CP3.CanonicalInputPlacement Nat Bool Unit String (\k => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) (activationCut 4) [0,4,5] extendedRegisteredRun full
    inputsAndPlacement = extendedProductionPlacement past (reachedPlacement before) extra
    0 previouslyCovered : LifecycleActorsCovered [0] past
    previouslyCovered = reachedBeforeLeafCoverage route
    0 blocks : ThreeBlocks full
    blocks = formThreeBlocks past (reachedParentOpening route (terminalActorActive (reachedTerminal before)))
      previouslyCovered extra (observeReachedLeafBlocks next)
    0 endpoint : CanonicalEndpointRelation Nat Bool Unit String (\k => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) (activationCut 4) end
    endpoint = extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries) (activationCut 4) end (extendedEndpointsObserved next)
    0 withdrawals : (endpointWithdrawnNames endpoint = [], endpointWithdrawnGenerations endpoint = [])
    withdrawals = extensionalWithdrawalLists (fst fixtureDictionaries) (snd fixtureDictionaries) (activationCut 4) end (extendedEndpointsObserved next)
    0 history : CanonicalRegistrationCorrespondence extendedRegisteredRun full (endpointWithdrawnGenerations endpoint)
    history = replace {p = CanonicalRegistrationCorrespondence extendedRegisteredRun full} (sym (snd withdrawals))
      (extendedReachedRegistration route (activationTrace nativeOriginalActivation) (activationTrace extra)
        (noActivationChildBirth nativeOriginalActivation) (noActivationChildBirth extra))
    0 facts :
      (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (activationCut 4) = True,
       noFailedFibers (activationCut 4) = True,
       quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True, noFailedFibers end = True)
    facts = bothActivatedQuiet next
    0 schedule : CanonicalSchedule Nat Bool Unit String (\k => Unit) registeredProtocol
      (fst fixtureDictionaries) (snd fixtureDictionaries) extendedRegisteredRun
    schedule = MkCanonicalSchedule end full (placementExternalInputsSame inputsAndPlacement)
      (appendRecoveryFreeDiscipline (activationTrace nativeOriginalActivation) (activationNoRecovery nativeOriginalActivation)
        (reachedOriginalDiscipline before) (activationDiscipline registeredProtocol nativeOriginalActivation))
      (appendRecoveryFreeDiscipline (activationTrace extra) (activationNoRecovery extra)
        (terminalDiscipline (reachedTerminal before)) (activationDiscipline registeredProtocol extra))
      [0,4,5] activatedOriginalLinearizes (blockFromOrder blocks)
      (blockOrderFromSupport blocks (orderUnique activatedOriginalLinearizes))
      (extendReachedCoverage previouslyCovered extra) inputsAndPlacement endpoint history

||| A closed finite instance of the **production** CanonicalSchedule, from
||| one call to the existing native scheduler plus a successful continuation
||| replay. No general canonical existence or convergence is asserted.
export
0 registeredALastQuietCanonical : ActivatedNativeSchedule
registeredALastQuietCanonical = case deferredLicensed of
  (final ** route ** braid) => makeActivatedNativeSchedule route
    (makeReachedScheduleCapital route braid) (reachedReplay final route braid)
