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

||| Walk the actual source roster and reuse each native block grammar. The
||| output is a proof-valued selector on precisely the supplied decomposition.
export
0 macroLegacyBlocks : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, end : SystemState name key value world error} -> {trace : Transitions first end} ->
  (roster : List name) ->
  (pick : (a : name) -> Elem a roster -> LocatedOpenEpisodeBlock name key world error value nameEq keyEq a trace) ->
  Maybe ((a : name) -> (site : Elem a roster) -> LegacyActorOnly a (blockBody (pick a site)))
macroLegacyBlocks [] pick = Just (\a, site => void (uninhabited site))
macroLegacyBlocks {name} (a :: rest) pick = case macroLegacyBody (blockActorOnly (pick a Here)) of
  Nothing => Nothing
  Just headOnly => case macroLegacyBlocks rest (\n, at => pick n (There at)) of
    Nothing => Nothing
    Just tailOnly => Just (select headOnly tailOnly)
  where
    0 select : LegacyActorOnly a (blockBody (pick a Here)) ->
      ((n : name) -> (at : Elem n rest) -> LegacyActorOnly n (blockBody (pick n (There at)))) ->
      (n : name) -> (at : Elem n (a :: rest)) -> LegacyActorOnly n (blockBody (pick n at))
    select headOnly tailOnly _ Here = headOnly
    select headOnly tailOnly n (There at) = tailOnly n at

||| A source-driven, legacy-restricted native replay branch. No reached
||| trace, layout, or endpoint is an argument. This constructs the existing
||| honest local chain, not a nominal replacement for the macro boundary.
export
0 macroLegacyReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (sourceOrder : List name) -> {targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, end : SystemState name key value world error} -> (source : Transitions first end) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (invariants : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks invariants) ->
  Maybe (OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks invariants safety)
macroLegacyReplay nameEq keyEq protocol sourceOrder swap source blocks invariants unique safety =
  case macroLegacyBlocks sourceOrder (decomposedBlock blocks) of
    Nothing => Nothing
    Just legacy => Just (o19ActualOperationalBlockSwap nameEq keyEq protocol swap source blocks invariants safety unique legacy)
