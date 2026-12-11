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
