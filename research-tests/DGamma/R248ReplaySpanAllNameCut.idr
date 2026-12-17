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

||| Produce a complete identity-named cut from two endpoint relations with
||| a common source. In the canonical-span consumer the left leg is derived
||| from replay; the supplied right leg can be reflexive at an equal anchor.
||| This cut alone proves neither canonical placement nor withdrawal.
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
