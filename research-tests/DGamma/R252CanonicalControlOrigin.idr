module DGamma.R252CanonicalControlOrigin

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246OperationalFinite
import DGamma.R247ControlPhase
import DGamma.R252FiniteControlOrigin
import Decidable.Equality

%default total
%unbound_implicits off

||| Read a control's operational phase using the selector result's own
||| realized finite chain and target alignment. No right-leg phase is used.
public export
0 r252CanonicalControlOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  (operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right inputs leftCapital rightCapital matching) ->
  (actor : name) -> {action : Action name key value world error} -> (control : O19LocalControl actor action) ->
  (original : LocatedActionOccurrence action (canonicalTrace (canonicalSchedule leftCapital))) ->
  (reached : LocatedActionOccurrence action (operationalTargetTrace operational) ** row : Fiber name key value world error **
    (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite
       (selectedPermutationRealized operational))) reached) = locatedActionOrdinal original,
     transitionTag (locatedTransition reached) = transitionTag (locatedTransition original),
     lookupFiber @{nameEq} actor (registry (actionBeforeState reached)) = Just row,
     R247ControlPhase nameEq control (actionBeforeState reached) (actionAfterState reached) (transitionTag (locatedTransition reached)) row))
r252CanonicalControlOrigin operational actor control original =
  r252FiniteControlOrigin (r246OperationalFinite (selectedPermutationRealized operational))
    (replayAligned (operationalTargetPremises operational)) actor control original
