module DGamma.R256ReadAcceptedRoster

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R256InspectDecomposition
import DGamma.R256LegacyObstruction
import DGamma.R256ObstructionExcludesLegacy
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence that all selected bodies are legacy rules out failure, but the
||| returned family is the classifier's actual family, not the input family.
public export
0 r256ReadAcceptedRoster :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {order : List name} ->
  {first, final : SystemState name key value world error} -> {source : Transitions first final} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq order source) ->
  ((actor : name) -> (member : Elem actor order) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) ->
  (found : ((actor : name) -> (member : Elem actor order) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) **
    r256InspectDecomposition blocks = Right found)
r256ReadAcceptedRoster {name} {order} blocks supplied = observe (r256InspectDecomposition blocks) Refl
  where
    0 observe :
      (seen : Either (actor : name ** member : Elem actor order ** R256LegacyObstruction (blockBody (decomposedBlock blocks actor member)))
        ((actor : name) -> (member : Elem actor order) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member)))) ->
      r256InspectDecomposition blocks = seen ->
      (found : ((actor : name) -> (member : Elem actor order) -> LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))) **
        r256InspectDecomposition blocks = Right found)
    observe (Left (actor ** member ** blocked)) exact =
      void (r256ObstructionExcludesLegacy blocked (supplied actor member))
    observe (Right found) exact = (found ** exact)
