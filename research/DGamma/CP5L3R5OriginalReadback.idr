module DGamma.CP5L3R5OriginalReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R5OriginalControlCase
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| All-name original readback: exact effects, with resolved controls or a
||| precise/undecided original-cell diagnosis at each fixed coordinate.
public export
record L3R5OriginalReadback
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {protocol : RegistrationProtocol key value world error}
  {initial, leftFinal, rightFinal : SystemState name key value world error}
  {left : Transitions initial leftFinal} {right : Transitions initial rightFinal}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right)
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left)
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) where
  constructor MkL3R5OriginalReadback
  0 originalAmbientExact : worldState leftFinal = worldState rightFinal
  0 originalTableExact : (actor : name) -> (wanted : key) ->
    lookupBinding {key} {value} @{keyEq} wanted (effectTables (projectEffectState @{nameEq} leftFinal) actor) =
    lookupBinding {key} {value} @{keyEq} wanted (effectTables (projectEffectState @{nameEq} rightFinal)
      (renameForward (expectedBridgeBijection inputs) actor))
  0 originalControlCases : (actor : name) ->
    L3R5OriginalControlCase name key world error value nameEq keyEq inputs leftCapital rightCapital actor
