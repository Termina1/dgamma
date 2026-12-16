module DGamma.CP5L3R56ClosedPath

import DGamma.Calculus
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5L3R56BeginProjection
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56ReplayPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Skip a previous complete selected episode by its actual Corollary 62
||| recovery. The checked Begin is a bridge; the recovery starts at its
||| physical post-Begin projection and ends at the actual Unload target.
public export
0 l3r56ClosedPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, pre, closed : SystemState name key value world error} -> {whole : Transitions first last} ->
  (episode : ClosedEpisode name key world error value nameEq keyEq actor pre closed) ->
  (0 embedded : OccurrenceEmbedding (closedTransitions episode) whole) ->
  TraceIndependent name key world error value keyEq whole ->
  L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} pre) (projectEffectState @{nameEq} closed)
l3r56ClosedPath nameEq keyEq actor {pre} {closed} episode embedded independent =
  L3R56Bridge (l3r56BeginProjection nameEq keyEq actor (closedOpening episode))
    (l3r56ReplayPath embedded (terminalRecoveryTheoremProof nameEq keyEq actor pre closed episode
      (traceIndependentUnderEmbedding embedded independent)))
