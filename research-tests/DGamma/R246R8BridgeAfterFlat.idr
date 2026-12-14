module DGamma.R246R8BridgeAfterFlat

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246OperationalFinite
import DGamma.R246R8OccurrenceConsumer
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Rewrite the actual R8/CrossTrace bridge consumer at the new flat map.
||| The ambient/table/control fields are unchanged. The existing supported
||| child witness remains the same witness on both endpoints; only its
||| exact source-origin equation is composed with the proven readback law.
||| This transports a supplied bridge, it does not produce one.
public export
0 r246R8BridgeAfterFlat :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions initial leftEnd} -> {right : Transitions initial rightEnd} ->
  {sameInputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming sameInputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital)} ->
  {operational : CertifiedOperationalCanonicalPermutation name key world error value protocol nameEq keyEq left right sameInputs
    leftCapital rightCapital matching} ->
  (execution : PermutedCanonicalExecution name key world error value protocol nameEq keyEq left right sameInputs leftCapital rightCapital operational) ->
  ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq left right sameInputs leftCapital
    (operationalTargetTrace operational) (permutationOccurrenceCorrespondence execution) rightCapital ->
  ReplayedCanonicalEndpointBridge name key world error value protocol nameEq keyEq left right sameInputs leftCapital
    (operationalTargetTrace operational) (finiteDerivationOccurrenceCorrespondence (r246OperationalFinite (selectedPermutationRealized operational))) rightCapital
r246R8BridgeAfterFlat execution bridge =
  case r246R8OccurrenceConsumer execution of
    (_, births, _, _, _, _) => MkReplayedCanonicalEndpointBridge
      (replayBridgeAmbient bridge) (replayBridgeTables bridge) (replayBridgeControls bridge)
      (\reached, supported => case replayedGeneratedBirthMatched bridge reached supported of
        (source ** (oldExact, rightMatch)) => (source ** (trans oldExact (sym (births reached)), rightMatch)))
