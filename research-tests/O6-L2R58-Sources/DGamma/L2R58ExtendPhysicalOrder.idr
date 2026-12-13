module DGamma.L2R58ExtendPhysicalOrder

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R39ExtendedWindow

%default total
%unbound_implicits off

||| Appending a foreign suffix to both located windows preserves the old
||| physical between-segment itself, not just the names' ordering.
export
0 extendPhysicalOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {lo, hi : name} ->
  {0 start, cut, end : SystemState name key value world error} ->
  {0 past : Transitions start cut} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke lo past) ->
  (next : LocatedOpenEpisodeBlock name key world error value ne ke hi past) ->
  (order : BlockBefore name key world error value ne ke past lo hi old next) ->
  (extra : Transitions cut end) ->
  (0 foreignLo : NoLifecycleBy lo extra) ->
  (0 foreignHi : NoLifecycleBy hi extra) ->
  (0 activeLo : supportedActiveAt @{ne} lo end = True) ->
  (0 activeHi : supportedActiveAt @{ne} hi end = True) ->
  (extended : BlockBefore name key world error value ne ke (appendTransitions past extra) lo hi
    (extendLocatedWindow old extra Refl foreignLo activeLo)
    (extendLocatedWindow next extra Refl foreignHi activeHi) **
    betweenBlocks extended = betweenBlocks order)
extendPhysicalOrder old next order extra foreignLo foreignHi activeLo activeHi =
  (MkBlockBefore (betweenBlocks order) (blocksOrderedInGlobal order) ** Refl)
