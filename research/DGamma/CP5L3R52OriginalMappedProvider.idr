module DGamma.CP5L3R52OriginalMappedProvider

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableAllNameStatic
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R45ForwardStaticLookup
import DGamma.CP5L3R47ActiveNotVestigial
import DGamma.CP5L3R47OriginalProviderAgreement
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R52MappedProviderReads
import DGamma.CP5L3R52MappedScanHit
import DGamma.CP5L3R52OriginalEndpointProvider
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the established bilateral original provider mapping, keeping the
||| two successful values independent. The paired provider component is
||| read from the actual ordinary static rows, not their payloads.
public export
0 l3r52OriginalMappedProvider :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} first = True -> bindings (registry first) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  (wanted : key) -> (position : Elem wanted (dependencies (componentDependencies component))) ->
  L3R52MappedProviderReads nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR wanted
    (l3r52ViewProviderAt viewL position) (l3r52ViewProviderAt (peerUndoView pair) position)
l3r52OriginalMappedProvider {name} {key} {world} {error} {value} {nameEq} {keyEq} {endL} {endR} {inputs}
    pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR totalL totalR wanted position =
  case l3r52OriginalEndpointProvider (leftOriginalUndo pair) alignedL valid quietL wanted position of
    (providedL ** nativeL ** (scanL, activeL, declaresL)) =>
      case l3r52OriginalEndpointProvider (rightOriginalUndo pair) alignedR valid quietR wanted position of
        (providedR ** nativeR ** (scanR, _, declaresR)) =>
          assemble providedL providedR nativeL nativeR scanL scanR activeL declaresL declaresR
            (l3r52MappedScanHit (currentNameBijection (endpointRenaming inputs))
              (l3r47OriginalProviderAgreement inputs demand protocol alignedL alignedR disciplineL disciplineR
                valid empty quietL quietR noFailureL noFailureR totalL totalR wanted) scanL scanR)
  where
    0 assemble : {providerL, providerR : name} ->
      (providedL, providedR : value wanted) ->
      (left : StableProviderValue name key world error value nameEq keyEq providerL wanted providedL endL) ->
      (right : StableProviderValue name key world error value nameEq keyEq providerR wanted providedR endR) ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endL) = Just providerL ->
      providerOf @{nameEq} @{keyEq} {value = value} {world = world} {error = error} wanted (registry endR) = Just providerR ->
      isActive (fiberLifecycle (stableValueFiber left)) = True ->
      Elem wanted (dependencies (componentProvisions (fiberComponent (stableValueFiber left)))) ->
      Elem wanted (dependencies (componentProvisions (fiberComponent (stableValueFiber right)))) ->
      renameForward (currentNameBijection (endpointRenaming inputs)) providerL = providerR ->
      L3R52MappedProviderReads nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR wanted providerL providerR
    assemble {providerL} providedL providedR left right scanL scanR activeL declaresL declaresR mapped =
      case l3r45ForwardStaticLookup inputs providerL (stableValueFiber left) (stableValueFound left)
        (l3r47ActiveNotVestigial (stableValueFiber left) (stableValueFound left) activeL)
        (l3r43PortableAllNameStatic inputs empty alignedL alignedR demand providerL) of
          (peer ** (found, sameComponent, _, _)) =>
            MkL3R52MappedProviderReads mapped scanL scanR providedL providedR left right
              (trans sameComponent (cong fiberComponent
                (justInjective (trans (sym found) (trans
                  (cong (\selected => lookupFiber @{nameEq} {value = value} {world = world} {error = error} selected (registry endR)) mapped)
                  (stableValueFound right)))))) declaresL declaresR
