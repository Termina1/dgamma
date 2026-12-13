module DGamma.L2R57ExtendedCut

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R33LeafBlocks
import DGamma.L2R39ExtendedWindow
import DGamma.L2R47Order

%default total
%unbound_implicits off

||| Extending an attached episode changes its future, not the dependent
||| state and native prefix through its body. The old and new global
||| endpoints are supplied to their respective projections separately.
export
0 extendedWindowThroughCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, cut, end : SystemState name key value world error} ->
  {0 past : Transitions first cut} -> {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor past) ->
  (extra : Transitions cut end) -> (0 exact : appendTransitions past extra = whole) ->
  (0 noMore : NoLifecycleBy actor extra) ->
  (0 finalActive : supportedActiveAt @{ne} actor end = True) ->
  windowThroughCut {first = first} {end = end} {whole = whole}
    (extendLocatedWindow old extra exact noMore finalActive) =
  windowThroughCut {first = first} {end = cut} {whole = past} old
extendedWindowThroughCut old extra exact noMore finalActive = Refl
