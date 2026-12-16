module DGamma.CP5L3R46ProviderBackward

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

||| A right pullback hit identifies a true left solution bit and hence an
||| ordinary pair. The right inverse identifies the pair's true right entry;
||| no right solution hypothesis is used.
public export
0 l3r46ProviderBackward :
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
    @{nameEq} @{keyEq} wanted (\actor => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
    (registryFibers {name} {key} {value} {world} {error} (registry endR)) = True ->
  providerFromPredicate {name} {key} {value} {world} {error}
    @{nameEq} @{keyEq} wanted candidate (registryFibers {name} {key} {value} {world} {error} (registry endL)) = True
l3r46ProviderBackward {name} {key} {value} {world} {error} inputs allNames candidate solution wanted hit =
  case l3r46ProviderWitness {value} {world} {error} nameEq keyEq
    (\actor => candidate (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
    wanted (registryFibers {name} {key} {value} {world} {error} (registry endR)) hit of
      (actor ** cell ** (member, supported, provides)) =>
        case l3r46SupportedStaticPair inputs candidate solution
          (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) supported
          (allNames (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)) of
            (left ** right ** (readL, readR, component)) =>
              l3r46ProviderHit nameEq keyEq candidate wanted
                (registryFibers {name} {key} {value} {world} {error} (registry endL))
                (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) left
                (l3r46MemberAtLookup nameEq (registry endL)
                  (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) left readL)
                supported
                (replace {p = \definition => listMember @{keyEq} wanted (dependencies (componentProvisions definition)) = True}
                  (trans (cong fiberComponent (justInjective (trans
                    (sym (l3r46LookupAtMember nameEq (registry endR) actor cell member))
                    (replace {p = \at => lookupFiber {name} {key} {value} {world} {error} @{nameEq} at (registry endR) = Just right}
                      (renameRightInverse (currentNameBijection (endpointRenaming inputs)) actor) readR)))) (sym component)) provides)
