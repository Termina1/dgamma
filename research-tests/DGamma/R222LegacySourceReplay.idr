module DGamma.R222LegacySourceReplay

import DGamma.Core
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19OperationalAssemblySpike
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret the native source core itself. This deliberately does not
||| authorize owned-child controls in the older restricted route.
export
0 macroLegacyCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {a : name} ->
  {first, end : SystemState name key value world error} -> {body : Transitions first end} ->
  ActorLifecycleCore nameEq a body -> Maybe (LegacyActorOnly a body)
macroLegacyCore CoreLifecycleEnd = Just LegacyActorEnd
macroLegacyCore (CoreLifecycleStep step rest native owned tail) = case macroLegacyCore tail of
  Nothing => Nothing
  Just legacy => Just (LegacyActorStep step rest native owned legacy)
macroLegacyCore (CoreYieldedRegistrationStep step rest inserted tail) = case macroLegacyCore tail of
  Nothing => Nothing
  Just legacy => Just (LegacyActorYield step rest inserted legacy)
macroLegacyCore (CoreChildRetireStep _ _ _ _ _ _ _ _) = Nothing
macroLegacyCore (CoreChildRemoveStep _ _ _ _ _ _ _ _) = Nothing

||| The selected legacy route is partial over the expanded grammar, not
||| over the language. Nothing does not mean that no macro route exists.
export
0 macroLegacyBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {a : name} ->
  {first, end : SystemState name key value world error} -> {body : Transitions first end} ->
  ActorLifecycleOnly nameEq a body -> Maybe (LegacyActorOnly a body)
macroLegacyBody (ActorWithoutForcedRoots core grammar) = macroLegacyCore grammar
macroLegacyBody (ActorWithForcedRoots core grammar bundle forced) = Nothing
