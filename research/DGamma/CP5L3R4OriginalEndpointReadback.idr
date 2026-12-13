module DGamma.CP5L3R4OriginalEndpointReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact effects plus a pointwise control classification. A blocked cell
||| is evidence of the unresolved ordinary relation, not evidence that the
||| ordinary relation fails. This is not SystemEquivalentByRenamingModuloVestigial.
public export
record OriginalEndpointReadback
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {protocol : RegistrationProtocol key value world error}
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  {left : Transitions initial leftFinal} {right : Transitions initial rightFinal}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) where
  constructor MkOriginalEndpointReadback
  0 readbackAmbient : worldState leftFinal = worldState rightFinal
  0 readbackTables : (actor : name) -> (wanted : key) ->
    lookupBinding {key} {value} @{keyEq} wanted (effectTables (projectEffectState @{nameEq} leftFinal) actor) =
    lookupBinding {key} {value} @{keyEq} wanted (effectTables (projectEffectState @{nameEq} rightFinal)
      (renameForward (expectedBridgeBijection inputs) actor))
  0 readbackControls : (actor : name) ->
    Either (EndpointFiberRelatedModuloVestigial name key world error value nameEq keyEq
      (generatedRegistrationTree inputs) (expectedBridgeBijection inputs) actor)
      (BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor)
