module DGamma.R278TargetSiteStart

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R278OriginalSiteMember

%default total
%unbound_implicits off

||| Constructor-owned start coordinates: unchanged at exterior sites, and
||| exactly the original left start / right-width offset at the moved sites.
public export
0 r278TargetSiteStart :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (leftIn : Elem (actorLeft swap) sourceOrder) -> (rightIn : Elem (actorRight swap) sourceOrder) ->
  {owner : name} -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) owner -> Nat
r278TargetSiteStart swap blocks leftIn rightIn {owner} (O19SiteBefore member) =
  transitionCount (traceBeforeBlock (decomposedBlock blocks owner (r278OriginalSiteMember swap leftIn rightIn (O19SiteBefore member))))
r278TargetSiteStart swap blocks leftIn rightIn O19SiteRight =
  transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) leftIn))
r278TargetSiteStart swap blocks leftIn rightIn O19SiteLeft =
  transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) leftIn)) +
    actorBlockTransitionCount (decomposedBlock blocks (actorRight swap) rightIn)
r278TargetSiteStart swap blocks leftIn rightIn {owner} (O19SiteAfter member) =
  transitionCount (traceBeforeBlock (decomposedBlock blocks owner (r278OriginalSiteMember swap leftIn rightIn (O19SiteAfter member))))
