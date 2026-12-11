module DGamma.R224LegacySyntax

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.Core
import DGamma.Coeffects
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Source grammar test: allow lifecycle and actor-yielded registrations,
||| but not owned-child retire/remove. Nothing about the reached trace.
public export
0 legacyCoreSyntax :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, end : SystemState name key value world error} -> {body : Transitions first end} ->
  ActorLifecycleCore nameEq actor body -> Bool
legacyCoreSyntax CoreLifecycleEnd = True
legacyCoreSyntax (CoreLifecycleStep _ _ _ _ tail) = legacyCoreSyntax tail
legacyCoreSyntax (CoreYieldedRegistrationStep _ _ _ tail) = legacyCoreSyntax tail
legacyCoreSyntax (CoreChildRetireStep _ _ _ _ _ _ _ _) = False
legacyCoreSyntax (CoreChildRemoveStep _ _ _ _ _ _ _ _) = False

||| Interpret successful source syntax as old native block capital. The
||| recursive success proof describes only the original block's grammar.
export
0 legacyCoreFromSyntax :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, end : SystemState name key value world error} -> {body : Transitions first end} ->
  (grammar : ActorLifecycleCore nameEq actor body) ->
  legacyCoreSyntax grammar = True -> LegacyActorOnly actor body
legacyCoreFromSyntax CoreLifecycleEnd _ = LegacyActorEnd
legacyCoreFromSyntax (CoreLifecycleStep step rest native owned tail) marked =
  LegacyActorStep step rest native owned (legacyCoreFromSyntax tail marked)
legacyCoreFromSyntax (CoreYieldedRegistrationStep step rest inserted tail) marked =
  LegacyActorYield step rest inserted (legacyCoreFromSyntax tail marked)
legacyCoreFromSyntax (CoreChildRetireStep _ _ _ _ _ _ _ _) Refl impossible
legacyCoreFromSyntax (CoreChildRemoveStep _ _ _ _ _ _ _ _) Refl impossible

||| The restricted route rejects a forced-root append even if its core
||| passes. This tests the source decomposition, not replay success.
public export
0 legacyBodySyntax :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, end : SystemState name key value world error} -> {body : Transitions first end} ->
  ActorLifecycleOnly nameEq actor body -> Bool
legacyBodySyntax (ActorWithoutForcedRoots _ grammar) = legacyCoreSyntax grammar
legacyBodySyntax (ActorWithForcedRoots _ _ _ _) = False

export
0 legacyBodyFromSyntax :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, end : SystemState name key value world error} -> {body : Transitions first end} ->
  (grammar : ActorLifecycleOnly nameEq actor body) ->
  legacyBodySyntax grammar = True -> LegacyActorOnly actor body
legacyBodyFromSyntax (ActorWithoutForcedRoots _ grammar) marked = legacyCoreFromSyntax grammar marked
legacyBodyFromSyntax (ActorWithForcedRoots _ _ _ _) Refl impossible
