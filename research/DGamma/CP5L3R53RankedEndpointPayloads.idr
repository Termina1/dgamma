module DGamma.CP5L3R53RankedEndpointPayloads

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R52MappedProviderReads
import DGamma.CP5L3R52RequiredProviderPayloads
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R53DemandInstallation
import DGamma.CP5L3R53LowerLocalInputs
import DGamma.CP5L3R53RankedOwnTable
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply R52's demanded endpoint payloads from smaller installed
||| providers only. The consumer's own seed and callback law are unused.
public export
0 l3r53RankedEndpointPayloads :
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
  {rank : Nat} -> registrationRank protocol component = Just rank -> L3R53LowerLocalInputs inputs protocol rank ->
  L3R52RequiredProviderPayloads nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR
    (dependencies (componentDependencies component))
l3r53RankedEndpointPayloads {value} {world} {error} {nameEq} {keyEq} {endL} {endR} {inputs} {rank}
    pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR
    totalL totalR consumerRank observe wanted position provider scan providedL providedR requestL requestR =
  case l3r53DemandInstallation pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
    noFailureL noFailureR totalL totalR wanted position of
    (reads ** _ ** _ ** _ ** _ ** _ ** _ ** providerBodies ** lower ** _ ** (providerRank, ownRank, strictly, gotL, gotR)) =>
      case justInjective (trans (sym (leftProviderScan reads)) scan) of
        sameProvider => justInjective
          (trans (sym requestL)
            (trans (sym (cong (\n => providerValueAt @{nameEq} @{keyEq} {value = value} {world = world} {error = error} n wanted endL) sameProvider))
              (trans (stableValuePresent (leftProviderSnapshot reads))
                (trans (trans (sym gotL) (trans
                  (cong (lookupBinding @{keyEq} wanted)
                    (l3r53RankedOwnTable providerBodies demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR
                      noFailureL noFailureR totalL totalR rank observe providerRank
                      (replace {p = LT lower} (justInjective (trans (sym ownRank) consumerRank)) strictly)))
                  gotR))
                  (trans (sym (stableValuePresent (rightProviderSnapshot reads)))
                    (trans (cong (\n => providerValueAt @{nameEq} @{keyEq} {value = value} {world = world} {error = error} n wanted endR)
                      (trans (sym (mappedProvider reads)) (cong (renameForward (currentNameBijection (endpointRenaming inputs))) sameProvider)))
                      requestR))))))
