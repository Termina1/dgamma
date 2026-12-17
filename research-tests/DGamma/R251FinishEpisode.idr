module DGamma.R251FinishEpisode

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R251SerialEpisode
import Decidable.Equality

%default total
%unbound_implicits off

||| Native Begin/Finish tile. There is no request replay or predicted
||| endpoint: the actual two checked evaluator equations index the tile.
public export
0 r251FinishEpisode :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, opened, finished : SystemState name key value world error) ->
  BeginStep nameEq keyEq actor before opened ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) opened = Just (LFinishTag, finished)) ->
  installedAt @{nameEq} actor opened = True -> installedAt @{nameEq} actor finished = True ->
  R251SerialEpisode name key world error value nameEq keyEq actor before
r251FinishEpisode nameEq keyEq actor before opened finished opening checked installedOpen installedFinish =
  R251Episode opened finished opening
    (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag checked) NoTransitions)
    (InstalledStep (LAdvance actor) LFinishTag checked NoTransitions installedOpen (InstalledEnd installedFinish))
    (ActorWithoutForcedRoots _ (CoreLifecycleStep _ _ Refl Refl CoreLifecycleEnd))
