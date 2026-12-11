module DGamma.R225LegacySiteFold

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Coeffects
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.R224LegacyCoordinates
import Decidable.Equality
import Data.List
import Data.Nat

%default total
%unbound_implicits off

||| Read the producer's actual crossings backwards: each node uses the
||| ordinal of its own native prefix, not its crossing's action label.
export
0 legacyBackwardCrossingSites :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (ordinal : Nat) -> renameBackward (legacyChainCoordinates chain) ordinal =
    o19SitesPull (o19CrossingSites chain) ordinal
legacyBackwardCrossingSites FiniteAdjacentSwapDone ordinal = Refl
legacyBackwardCrossingSites
  (FiniteAdjacentSwapStep current earlier left right later orientation diamond result target rest) ordinal =
    cong (renameBackward (legacyTransposeAt (transitionCount earlier)))
      (legacyBackwardCrossingSites rest ordinal)
