module DGamma.R278TargetSite

import Data.List
import Data.List.Elem
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedBlocksSpike
import DGamma.R278ClassifyNativeSite

%default total
%unbound_implicits off

||| Classify a real target membership through the actual order equation.
public export
0 r278TargetSite : {name : Type} -> {sourceOrder, targetOrder : List name} ->
  (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) -> {selected : name} ->
  Elem selected targetOrder -> O19SwapSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap) selected
r278TargetSite swap {selected} member =
  r278ClassifyNativeSite (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)
    (replace {p = Elem selected} (actorAfterExact swap) member)
