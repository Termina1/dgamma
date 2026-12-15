module DGamma.R249ExactEndpointFromIdentityRelay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import DGamma.R248IdentityRenamedControls
import Decidable.Equality

%default total
%unbound_implicits off

||| An authentic relay of original endpoints under an accepted identity map
||| lands entirely in the exact-control branch of the CP3 endpoint quotient.
||| No vestigial packet is manufactured from an empty withdrawal list.
public export
0 r249ExactEndpointFromIdentityRelay :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  currentNameBijection (endpointRenaming inputs) = identityNameBijection ->
  RelationalReplayEndpoint name key world error value nameEq keyEq leftFinal rightFinal ->
  SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq
    (generatedRegistrationTree inputs) (currentNameBijection (endpointRenaming inputs))
r249ExactEndpointFromIdentityRelay {name} {key} {world} {error} {value} nameEq keyEq {leftFinal} {rightFinal} left right inputs identity relay =
  replace {p = SystemEquivalentByRenamingModuloVestigial name key world error value nameEq keyEq (generatedRegistrationTree inputs)}
    (sym identity)
    (MkSystemEquivalentByRenamingModuloVestigial (ambientExact (replayedEffects relay))
      (\selected, binding => atBinding binding (effectTables (projectEffectState @{nameEq} leftFinal) selected)
        (effectTables (projectEffectState @{nameEq} rightFinal) selected) (tablesExact (replayedEffects relay) selected))
      (\selected => MkEndpointFiberRelatedModuloVestigial
        (Left (r248IdentityRenamedControls (controlPointwise (replayedControls relay) selected)))))
  where
    0 atBinding : (selected : key) -> (source, target : CoeffectContext key value) ->
      bindings source = bindings target -> lookupBinding @{keyEq} selected source = lookupBinding @{keyEq} selected target
    atBinding selected (MkCoeffectContext leftEntries leftUnique) (MkCoeffectContext rightEntries rightUnique) entries =
      cong (lookupEntries @{keyEq} selected) entries
