module DGamma.R275FullImageWidth

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R246TypedForwardReadback
import DGamma.R275BlockImageRetention

%default total
%unbound_implicits off

||| Necessity of width containment is nonvacuous. Locate the last actual
||| source slot (possibly the Begin), then follow that very occurrence
||| through this finite history before applying full image retention.
public export
0 r275FullImageWidth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} -> {owner : name} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourceBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  (reachedBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner target) ->
  R275BlockImageRetention chain sourceBlock reachedBlock ->
  LTE (actorBlockTransitionCount sourceBlock) (actorBlockTransitionCount reachedBlock)
r275FullImageWidth chain sourceBlock reachedBlock retains =
  case o19SelectBlockOrdinal sourceBlock (transitionCount (blockBody sourceBlock)) reflexive of
    MkO19OccurrenceAt _ original originalAt => case r246TypedForwardReadback chain original of
      (reached ** (at, _, _)) => case retains reached (transitionCount (blockBody sourceBlock)) reflexive (trans at originalAt) of
        (_, inside, _) => inside
