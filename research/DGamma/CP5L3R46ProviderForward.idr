module DGamma.CP5L3R46ProviderForward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R46LookupAtMember
import DGamma.CP5L3R46MemberAtLookup
import DGamma.CP5L3R46ProviderHit
import DGamma.CP5L3R46ProviderWitness
import DGamma.CP5L3R46SupportedStaticPair
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A left predicate-provider hit yields a right hit at the same declared key.
||| The solution bit at its raw image is read by the supplied left inverse.
public export
0 l3r46ProviderForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ((actor : name) -> L3R41StaticDisposition inputs actor
    (renameForward (currentNameBijection (endpointRenaming inputs)) actor)) ->
  (candidate : name -> Bool) -> SupportSolution {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate endL ->
  (wanted : key) ->
  providerFromPredicate {name} {key} {value = value} {world = world} {error = error}
    @{nameEq} @{keyEq} wanted candidate (registryFibers {name} {key} {value} {world} {error} (registry endL)) = True ->
  providerFromPredicate {name} {key} {value = value} {world = world} {error = error}
    @{nameEq} @{keyEq} wanted (\actor => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
    (registryFibers {name} {key} {value} {world} {error} (registry endR)) = True
l3r46ProviderForward {name} {key} {value} {world} {error} inputs allNames candidate solution wanted hit =
  case l3r46ProviderWitness {value} {world} {error} nameEq keyEq candidate wanted (registryFibers {name} {key} {value} {world} {error} (registry endL)) hit of
    (actor ** cell ** (member, supported, provides)) =>
      case l3r46SupportedStaticPair inputs candidate solution actor supported (allNames actor) of
        (left ** right ** (readL, readR, component)) =>
          l3r46ProviderHit nameEq keyEq
            (\at => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) at))
            wanted (registryFibers {name} {key} {value} {world} {error} (registry endR))
            (renameForward (currentNameBijection (endpointRenaming inputs)) actor) right
            (l3r46MemberAtLookup nameEq (registry endR)
              (renameForward (currentNameBijection (endpointRenaming inputs)) actor) right readR)
            (trans (cong candidate (renameLeftInverse (currentNameBijection (endpointRenaming inputs)) actor)) supported)
            (replace {p = \definition => listMember @{keyEq} wanted (dependencies (componentProvisions definition)) = True}
              (trans (cong fiberComponent (justInjective (trans
                (sym (l3r46LookupAtMember nameEq (registry endL) actor cell member)) readL))) component) provides)
