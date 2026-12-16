module DGamma.CP5L3R54ClosedOwnEntries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4TerminalRecovery
import DGamma.CP5L3R54ReplayOwnEntries
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Corollary 62 on the actual installed body and its literal checked Unload,
||| projected only to the complete ordered entries of the selected actor.
public export
0 l3r54ClosedOwnEntries :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {pre, afterState : SystemState name key value world error} ->
  (episode : ClosedEpisode name key world error value nameEq keyEq actor pre afterState) ->
  TraceIndependent name key world error value keyEq (closedTransitions episode) ->
  bindings (effectTables (projectEffectState @{nameEq} (closedStartState episode)) actor) =
  bindings (effectTables (projectEffectState @{nameEq} afterState) actor)
l3r54ClosedOwnEntries nameEq keyEq actor {pre} {afterState} episode independent =
  l3r54ReplayOwnEntries (terminalRecoveryTheoremProof nameEq keyEq actor pre afterState episode independent)
