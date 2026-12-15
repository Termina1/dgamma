module DGamma.R256ObstructionUnmarked

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R227EmptyRootSyntax
import DGamma.R256LegacyObstruction
import DGamma.R256ObstructionExcludesLegacy
import Decidable.Equality

%default total
%unbound_implicits off

||| A concrete obstruction entails exactly a False R227 flag for this body.
public export
0 r256ObstructionUnmarked :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, final : SystemState name key value world error} -> {body : Transitions first final} ->
  (grammar : ActorLifecycleOnly nameEq actor body) -> R256LegacyObstruction body ->
  legacyEmptyWrapperSyntax grammar = False
r256ObstructionUnmarked grammar obstruction = observe (legacyEmptyWrapperSyntax grammar) Refl
  where
    0 observe : (seen : Bool) -> legacyEmptyWrapperSyntax grammar = seen -> legacyEmptyWrapperSyntax grammar = False
    observe False exact = exact
    observe True exact = void (r256ObstructionExcludesLegacy obstruction (legacyFromEmptyWrapperSyntax grammar exact))
