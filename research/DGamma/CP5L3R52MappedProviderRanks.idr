module DGamma.CP5L3R52MappedProviderRanks

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R52MappedProviderReads
import DGamma.CP5L3R52ReachedPrecedenceRank
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Descend from a literal dependency of a surviving consumer to the
||| rank shared by the two actual matched provider components.
public export
0 l3r52MappedProviderRanks :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, endL, endR : SystemState name key value world error} -> {tape : Transitions first endL} ->
  {raw : NameBijection name} -> {providerL, providerR : name} -> {wanted : key} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  (body : L3R48OriginalUndo nameEq keyEq actor tape component parent bit table undo view) ->
  (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tape -> RegistrationDiscipline protocol nameEq tape ->
  registryWellFormed @{nameEq} @{keyEq} first = True -> bindings (registry first) = [] ->
  Elem wanted (dependencies (componentDependencies component)) ->
  (reads : L3R52MappedProviderReads nameEq keyEq raw endL endR wanted providerL providerR) ->
  (lower : Nat ** upper : Nat **
    ( registrationRank protocol (fiberComponent (stableValueFiber (leftProviderSnapshot reads))) = Just lower,
      registrationRank protocol (fiberComponent (stableValueFiber (rightProviderSnapshot reads))) = Just lower,
      registrationRank protocol component = Just upper,
      LT lower upper ))
l3r52MappedProviderRanks {nameEq} {keyEq} {first} {tape} {actor} {component} {parent} {bit} {table} {undo} {view}
    {providerL} {wanted} body protocol aligned discipline valid empty position reads =
  case l3r52ReachedPrecedenceRank nameEq keyEq protocol (MkReachedFromEmpty first tape aligned empty valid) discipline
    {provider = providerL} {consumer = actor}
    (MkPrecedenceEdge wanted (stableValueFiber (leftProviderSnapshot reads)) (MkFiber component parent bit table (Active undo view))
      (stableValueFound (leftProviderSnapshot reads)) (originalUndoLookup body) (leftProviderDeclares reads) position) of
      (lower ** upper ** (rankP, rankC, lowerThan)) =>
        (lower ** upper ** (rankP, trans (sym (cong (registrationRank protocol) (sameProviderComponent reads))) rankP, rankC, lowerThan))
