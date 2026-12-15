module DGamma.R266FollowRelease

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R246TypedForwardReadback
import DGamma.R266EmbedOccurrence
import DGamma.R266ReleaseOccurrence
import DGamma.R266SameOccurrenceCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow the selected original release, via its physical ordinal, to
||| the exact returned tape. A same-label Remove elsewhere is not chosen.
public export
0 r266FollowRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, first, boundary : SystemState name key value world error} ->
  (source : Transitions initial sourceEnd) -> {target : Transitions initial targetEnd} ->
  (front : Transitions initial first) -> (core : Transitions first boundary) -> (back : Transitions boundary sourceEnd) ->
  appendTransitions front (appendTransitions core back) = source ->
  {owner : name} -> {component : Component key value world error} ->
  (release : AttachedRelease name key world error value nameEq owner core component) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  R266ReleaseOccurrence release chain (transitionCount front)
r266FollowRelease source front core back exact release chain =
  case r266EmbedOccurrence source front core back exact (releaseOccurrence release) of
    (local ** (sourceCut, sourceAt, sourceTag)) => case r246TypedForwardReadback chain local of
      (hit ** (origin, tag, _)) => MkR266ReleaseOccurrence hit (trans origin sourceAt)
        (trans (r266SameOccurrenceCut (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit) local origin)
          sourceCut) (trans tag sourceTag)
