module DGamma.CP5L3R47ProviderBackward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R41StaticDisposition
import DGamma.CP5L3R45BackwardStaticLookup
import DGamma.CP5L3R47ActiveAtLookup
import DGamma.CP5L3R47ActiveNotVestigial
import DGamma.CP5L3R47InstalledDeclares
import DGamma.CP5L3R47ReachedProviderOfDeclared
import DGamma.CP5L3R47SelectedInstalled
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a selected right provider at the exact raw preimage. Its right
||| Active bit is read at the actual query using the supplied right inverse.
public export
0 l3r47ProviderBackward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  ((selected : name) -> L3R41StaticDisposition inputs selected
    (renameForward (currentNameBijection (endpointRenaming inputs)) selected)) ->
  ((selected : name) -> supportedActiveAt @{nameEq} selected endL =
    supportedActiveAt @{nameEq} (renameForward (currentNameBijection (endpointRenaming inputs)) selected) endR) ->
  (reached : ReachedFromEmpty name key world error value nameEq keyEq endL) ->
  TraceComponentsTotal nameEq keyEq (reachTrace reached) ->
  (wanted : key) -> (actor : name) ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endR) = Just actor ->
  providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endL) =
    Just (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
l3r47ProviderBackward {name} {key} {world} {error} {value} {nameEq} {keyEq} inputs allStatic allActive reached traceTotal wanted actor selected =
  cross (providerOfSound nameEq keyEq wanted actor (registry endR) selected)
  where
    0 alignedPhase : supportedActiveAt @{nameEq} (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) endL =
      supportedActiveAt @{nameEq} actor endR
    alignedPhase = trans (allActive (renameBackward (currentNameBijection (endpointRenaming inputs)) actor))
      (cong (\n : name => supportedActiveAt @{nameEq} n endR)
        (renameRightInverse (currentNameBijection (endpointRenaming inputs)) actor))

    0 cross : ProviderOfSound name key world error value nameEq keyEq wanted actor (registry endR) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endL) =
        Just (renameBackward (currentNameBijection (endpointRenaming inputs)) actor)
    cross sound = case l3r45BackwardStaticLookup inputs actor (providerOfFiber sound) (providerOfLookup sound)
      (l3r47ActiveNotVestigial (providerOfFiber sound) (providerOfLookup sound) (providerOfActive sound)) allStatic of
      (peer ** (found, component, _, _)) => l3r47ReachedProviderOfDeclared nameEq keyEq reached traceTotal
        (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) peer found
        (trans (sym (l3r47ActiveAtLookup nameEq endL
          (renameBackward (currentNameBijection (endpointRenaming inputs)) actor) peer found))
          (trans alignedPhase
            (trans (l3r47ActiveAtLookup nameEq endR actor (providerOfFiber sound) (providerOfLookup sound))
              (providerOfActive sound))))
        wanted (replace {p = \c : Component key value world error => Elem wanted (dependencies (componentProvisions c))}
          (sym component) (l3r47InstalledDeclares keyEq wanted (providerOfFiber sound) (l3r47SelectedInstalled sound)))
