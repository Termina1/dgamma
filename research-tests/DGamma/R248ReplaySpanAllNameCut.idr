module DGamma.R248ReplaySpanAllNameCut

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.CP5O20EpisodeSynchronizationSpike
import DGamma.R248IdentityRenamedControls
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce a complete identity-named cut across two actual relational
||| replays from a common state. The proof uses ordered effect tables and
||| full controls; the span is not a canonical-endpoint or withdrawal proof.
public export
0 r248ReplaySpanAllNameCut :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {common, left, right : SystemState name key value world error} ->
  RelationalReplayEndpoint name key world error value nameEq keyEq common left ->
  RelationalReplayEndpoint name key world error value nameEq keyEq common right ->
  O20AllNameCut name key world error value nameEq identityNameBijection left right
r248ReplaySpanAllNameCut nameEq keyEq left right =
  MkO20AllNameCut (MkRenamedRuntimeEffects
    (trans (sym (ambientExact (replayedEffects left))) (ambientExact (replayedEffects right)))
    (\selected => trans (sym (tablesExact (replayedEffects left) selected)) (tablesExact (replayedEffects right) selected)))
    (\selected => r248IdentityRenamedControls
      (fiberControlMaybeTransitive (fiberControlMaybeSymmetric (controlPointwise (replayedControls left) selected))
        (controlPointwise (replayedControls right) selected)))
