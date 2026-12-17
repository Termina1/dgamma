module DGamma.L2R39ExtendedWindow

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R33LeafBlocks
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift an authentic old block to an explicitly identified larger run.
||| The post-window is literally old-after ++ extra, which lets later
||| order proofs read its data without reducing the old block producer.
public export
0 extendLocatedWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} ->
  {0 first, cut, end : SystemState name key value world error} ->
  {0 past : Transitions first cut} -> {0 whole : Transitions first end} ->
  (old : LocatedOpenEpisodeBlock name key world error value ne ke actor past) ->
  (extra : Transitions cut end) -> (0 exact : appendTransitions past extra = whole) ->
  (0 noMore : NoLifecycleBy actor extra) ->
  (0 finalActive : supportedActiveAt @{ne} actor end = True) ->
  LocatedOpenEpisodeBlock name key world error value ne ke actor whole
extendLocatedWindow old extra exact noMore finalActive = MkLocatedOpenEpisodeBlock
  (blockPreStart old) (blockStart old) (blockEnd old) (traceBeforeBlock old) (blockOpening old)
  (blockBody old) (blockBodyInstalled old) (blockActorOnly old) (appendTransitions (traceAfterBlock old) extra)
  (noEarlierLifecycle old) (appendNoActorLife (noLaterLifecycle old) noMore) finalActive
  (trans (cong (\segment => appendTransitions (traceBeforeBlock old)
    (MoreTransitions (beginTransition (blockOpening old)) segment))
    (sym (appendTransitionsAssociative (blockBody old) (traceAfterBlock old) extra)))
    (trans (sym (appendTransitionsAssociative (traceBeforeBlock old)
      (MoreTransitions (beginTransition (blockOpening old)) (appendTransitions (blockBody old) (traceAfterBlock old))) extra))
      (trans (cong (\run => appendTransitions run extra) (blockDecomposition old)) exact)))
