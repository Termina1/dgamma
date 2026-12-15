module DGamma.R254SourceEdgeInBlock

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The replay origin is the very edge in the selected block: agreement
||| of absolute ordinals suffices, even if the same label occurs elsewhere.
public export
0 r254SourceEdgeInBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {start, end : SystemState name key value world error} -> {source : Transitions start end} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source) ->
  {label : Action name key value world error} -> (origin : LocatedActionOccurrence label source) ->
  (position : Nat) -> (local : O19OccurrenceAt name key world error value (actorBlockTrace block) position) ->
  locatedActionOrdinal origin = transitionCount (traceBeforeBlock block) + position ->
  OccursIn (locatedTransition origin) (actorBlockTrace block)
r254SourceEdgeInBlock {name} {key} {world} {error} {value} {source} block origin position local exact =
  useGlobal (o19EmbedLocalOrdinal source (traceBeforeBlock block) (actorBlockTrace block) (traceAfterBlock block)
    (blockDecomposition block) position local)
    (o19EmbeddedLocalMember source (traceBeforeBlock block) (actorBlockTrace block) (traceAfterBlock block)
      (blockDecomposition block) position local)
  where
    0 useGlobal : (global : O19OccurrenceAt name key world error value source
        (transitionCount (traceBeforeBlock block) + position)) ->
      OccursIn (locatedTransition (atLocation global)) (actorBlockTrace block) ->
      OccursIn (locatedTransition origin) (actorBlockTrace block)
    useGlobal global member = o19SamePhysicalMember (o19LocatedPhysical origin)
      (replace {p = \at => O19PhysicalAt (locatedTransition (atLocation global)) at source}
        (trans (atOrdinal global) (sym exact)) (o19LocatedPhysical (atLocation global))) member
