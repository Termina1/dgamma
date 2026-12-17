module DGamma.R275BlockHitAt

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike

%default total
%unbound_implicits off

||| Turn a bounded relative coordinate into membership of the actual
||| reached hit in the native block, by physical position on the same tape.
public export
0 r275BlockHitAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner tape) ->
  {request : Action name key value world error} -> (hit : LocatedActionOccurrence request tape) ->
  (slot : Nat) -> LT slot (actorBlockTransitionCount block) ->
  transitionCount (traceBeforeBlock block) + slot = locatedActionOrdinal hit ->
  OccursIn (locatedTransition hit) (actorBlockTrace block)
r275BlockHitAt {tape} block hit slot bound expected =
  read (o19SelectOrdinal (actorBlockTrace block) slot bound)
  where
    0 read : O19OccurrenceAt name key world error value (actorBlockTrace block) slot ->
      OccursIn (locatedTransition hit) (actorBlockTrace block)
    read local = compare (o19EmbedLocalOrdinal tape (traceBeforeBlock block) (actorBlockTrace block)
      (traceAfterBlock block) (blockDecomposition block) slot local)
      (o19EmbeddedLocalMember tape (traceBeforeBlock block) (actorBlockTrace block)
        (traceAfterBlock block) (blockDecomposition block) slot local)
      where
        0 compare : (chosen : O19OccurrenceAt name key world error value tape (transitionCount (traceBeforeBlock block) + slot)) ->
          OccursIn (locatedTransition (atLocation chosen)) (actorBlockTrace block) ->
          OccursIn (locatedTransition hit) (actorBlockTrace block)
        compare (MkO19OccurrenceAt _ chosen at) member =
          o19SamePhysicalMember (o19LocatedPhysical hit) (replace {p = \index =>
            O19PhysicalAt (locatedTransition chosen) index tape} (trans at expected) (o19LocatedPhysical chosen)) member
