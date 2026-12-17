module DGamma.R263TerminalSupport

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261RunEndsAt
import DGamma.R263RunFinalRow
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read both actual endpoint lookups against the checked row relation.
||| The source block's final support hence transfers to the run's actual
||| terminal state, independently of any exterior lifecycle exclusion.
public export
0 r263TerminalSupport : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel, reachedAt : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} ->
  {reached : R258RootCursor name key world error value protocol nameEq keyEq source root component origin reachedAt} ->
  R261RunEndsAt run reached ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet)) ->
  supportedActiveAt {name} {key} {value} {world} {error} @{nameEq} owner (cursorFinal (rootCursor reached)) = True
r263TerminalSupport {name} {key} {world} {error} {value} nameEq {owner} {packet} {reached} ends block =
  trans (sym (o19SupportedActiveObserved nameEq owner (cursorFinal (rootCursor packet)) (cursorFinal (rootCursor reached))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry (cursorFinal (rootCursor packet))))
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} owner (registry (cursorFinal (rootCursor reached))))
    Refl Refl (r263RunFinalRow ends owner))) (blockActiveAtFinal block)
