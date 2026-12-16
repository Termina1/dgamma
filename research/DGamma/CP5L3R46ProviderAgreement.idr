module DGamma.CP5L3R46ProviderAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R46ProviderBackward
import DGamma.CP5L3R46ProviderForward
import Decidable.Equality

%default total
%unbound_implicits off

||| Equality of the actual provider tests, including their false cases.
||| No scan order or right-side solution is assumed.
public export
0 l3r46ProviderAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ((actor : name) -> L3R41StaticDisposition inputs actor
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (candidate : name -> Bool) -> SupportSolution {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate endL ->
  (wanted : key) ->
  providerFromPredicate {name} {key} {value} {world} {error}
    @{nameEq} @{keyEq} wanted candidate (registryFibers {name} {key} {value} {world} {error} (registry endL)) =
  providerFromPredicate {name} {key} {value} {world} {error}
    @{nameEq} @{keyEq} wanted (\actor => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
    (registryFibers {name} {key} {value} {world} {error} (registry endR))
l3r46ProviderAgreement inputs allNames candidate solution wanted =
  agree _ _
    (l3r46ProviderForward inputs allNames candidate solution wanted)
    (l3r46ProviderBackward inputs allNames candidate solution wanted)
  where
    0 agree : (left, right : Bool) -> (left = True -> right = True) -> (right = True -> left = True) -> left = right
    agree False False _ _ = Refl
    agree False True _ backward = backward Refl
    agree True False forward _ = sym (forward Refl)
    agree True True _ _ = Refl
