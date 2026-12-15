module DGamma.R275BlockImageRetention

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike

%default total
%unbound_implicits off

||| One-way full physical retention on an already supplied replay:
||| every native hit from a selected source slot is at the same local
||| slot of the reached block and belongs to that actual reached body.
||| No converse for target-only extensions, and no replay license.
public export
0 R275BlockImageRetention : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} -> {owner : name} ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner target -> Type
R275BlockImageRetention {name} {key} {world} {error} {value} {target} chain sourceBlock reachedBlock =
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request target) ->
  (slot : Nat) -> LT slot (actorBlockTransitionCount sourceBlock) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) =
    transitionCount (traceBeforeBlock sourceBlock) + slot ->
  (transitionCount (traceBeforeBlock reachedBlock) + slot = locatedActionOrdinal hit,
   LT slot (actorBlockTransitionCount reachedBlock),
   OccursIn (locatedTransition hit) (actorBlockTrace reachedBlock))
