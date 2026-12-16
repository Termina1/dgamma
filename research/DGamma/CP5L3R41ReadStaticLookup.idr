module DGamma.CP5L3R41ReadStaticLookup

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R23NativeGenerationProjection
import DGamma.CP5L3R41DecVestigial
import DGamma.CP5L3R41StaticLookup
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect the actual registry, then recover the live stamp on a hit
||| from the corresponding unary original scan. The discarded list is
||| the same native scan's list, not a separately supplied classification.
public export
0 l3r41ReadStaticLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {finalIndex : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan nameEq Z emptyRegistrationIndex tape finalIndex events ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  bindings (registry initial) = [] -> (actor : name) ->
  L3R41StaticLookup nameEq keyEq (indexedLiveGenerations finalIndex) (indexedDeletedGenerations finalIndex) end actor
l3r41ReadStaticLookup {name} {key} {world} {error} {value} {nameEq} {keyEq} {end} {tape} {finalIndex}
    scan aligned empty actor = observe (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry end)) Refl
  where
    0 observe : (seen : Maybe (Fiber name key value world error)) -> lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry end) = seen ->
      L3R41StaticLookup nameEq keyEq (indexedLiveGenerations finalIndex) (indexedDeletedGenerations finalIndex) end actor
    observe Nothing exact = MkL3R41StaticLookup (Left exact)
    observe (Just cell) exact = case l3r23NativeGenerationProjection scan of
      (last ** indexed) => case currentDomainFromEmptyScan name key world error value nameEq keyEq tape last
        (indexedLiveGenerations finalIndex) indexed aligned empty actor cell exact of
          (stamp ** current) => case l3r41DecVestigial {deleted = indexedDeletedGenerations finalIndex}
            actor stamp current cell exact of
              Yes vestigial => MkL3R41StaticLookup (Right (Left vestigial))
              No ordinary => MkL3R41StaticLookup (Right (Right (stamp ** cell ** (current, exact, ordinary))))
