module DGamma.CP5L3R52OriginalRankedProvider

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R52MappedProviderReads
import DGamma.CP5L3R52MappedProviderRanks
import DGamma.CP5L3R52OriginalMappedProvider
import DGamma.CP5L3R52ViewProviderAt
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Descend at each actual demanded endpoint provider. The returned rank
||| belongs to both provider rows and is strictly below the consumer's.
public export
0 l3r52OriginalRankedProvider :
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
  (reads : L3R52MappedProviderReads nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR wanted
      (l3r52ViewProviderAt viewL position) (l3r52ViewProviderAt (peerUndoView pair) position) **
    lower : Nat ** upper : Nat **
    ( registrationRank protocol (fiberComponent (stableValueFiber (leftProviderSnapshot reads))) = Just lower,
      registrationRank protocol (fiberComponent (stableValueFiber (rightProviderSnapshot reads))) = Just lower,
      registrationRank protocol component = Just upper,
      LT lower upper ))
l3r52OriginalRankedProvider pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR
    totalL totalR wanted position =
  bind (l3r52OriginalMappedProvider pair demand protocol alignedL alignedR disciplineL disciplineR
    valid empty quietL quietR noFailureL noFailureR totalL totalR wanted position)
  where
    0 bind : (reads : L3R52MappedProviderReads nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR wanted
      (l3r52ViewProviderAt viewL position) (l3r52ViewProviderAt (peerUndoView pair) position)) ->
      (checked : L3R52MappedProviderReads nameEq keyEq (currentNameBijection (endpointRenaming inputs)) endL endR wanted
        (l3r52ViewProviderAt viewL position) (l3r52ViewProviderAt (peerUndoView pair) position) **
        lower : Nat ** upper : Nat **
        ( registrationRank protocol (fiberComponent (stableValueFiber (leftProviderSnapshot checked))) = Just lower,
          registrationRank protocol (fiberComponent (stableValueFiber (rightProviderSnapshot checked))) = Just lower,
          registrationRank protocol component = Just upper,
          LT lower upper ))
    bind reads = (reads ** l3r52MappedProviderRanks (leftOriginalUndo pair) protocol alignedL disciplineL valid empty position reads)
