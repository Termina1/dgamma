module DGamma.CP5L3R53InstalledCutCapability

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R52OriginalPayload
import DGamma.CP5L3R52PayloadAtCut
import DGamma.CP5L3R52ResolveSuccessfulEntries
import DGamma.CP5L3R52ViewLookupAt
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read one original installed episode at a genuine physical split. The
||| vector at that cut and at its endpoint is the same successful vector.
public export
0 l3r53InstalledCutCapability :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, cut, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  (prior : Transitions (openingStart (nativeOpening body)) cut) -> (following : Transitions cut last) ->
  appendTransitions prior following = traceAfterLastOpening (nativeOpening body) ->
  (capability : DepValues key value (dependencies (componentDependencies component)) **
    ( resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry cut) = Just capability,
      resolveCommittedValues @{nameEq} @{keyEq} {value = value} {world = world} {error = error}
        (dependencies (componentDependencies component)) view (registry last) = Just capability ))
l3r53InstalledCutCapability {name} {key} {world} {error} {value} {nameEq} {keyEq} {cut} {last} {component} {view}
    body aligned valid prior following split =
  l3r52ResolveSuccessfulEntries nameEq keyEq (dependencies (componentDependencies component)) cut last view view
    (\wanted, index => case l3r52OriginalPayload body aligned valid wanted (l3r52ViewProviderAt view index)
        (l3r52ViewLookupAt keyEq view (uniqueDependencies (componentDependencies component)) index) of
      (provided ** (_, native)) => (provided **
        ( l3r52PayloadAtCut prior following (replace
            {p = ProviderValueConstant name key world error value nameEq keyEq (l3r52ViewProviderAt view index) wanted provided}
            (sym split) (providerTraceValues native)),
          stableValuePresent (finalProviderSnapshot native) )))
