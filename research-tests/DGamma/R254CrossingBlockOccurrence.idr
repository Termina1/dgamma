module DGamma.R254CrossingBlockOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R249LocatePhysicalRead
import DGamma.R253CrossingLabel
import DGamma.R254ReadWithinBlock
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Pull an authentic current crossing back through its original physical
||| coordinate and produce a located occurrence in that exact source block.
public export
0 r254CrossingBlockOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last, currentFirst, currentLast : SystemState name key value world error} ->
  {source : Transitions first last} -> {current : Transitions currentFirst currentLast} ->
  {origins : ActionRegistrationReplayCorrespondence name key world error value source current} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source) ->
  (position : Nat) -> LT position (actorBlockTransitionCount block) ->
  {label : Action name key value world error} -> {ordinal : Nat} ->
  (cross : NodeCrossesSourceBlockPosition name key world error value nameEq keyEq
    source current origins block position label ordinal) ->
  (local : LocatedActionOccurrence label (actorBlockTrace block) **
    (locatedActionOrdinal local = position,
     locatedActionOrdinal (replayActionOrigin origins (currentNodeOccurrence cross)) =
       transitionCount (traceBeforeBlock block) + locatedActionOrdinal local))
r254CrossingBlockOccurrence {origins} block position bound {label} cross =
  case r249LocatePhysicalRead (actorBlockTrace block) position label
         (trans (sym (r254ReadWithinBlock block position bound)) (r253CrossingLabel cross)) of
    (local ** atPosition) =>
      (local ** (atPosition, trans (sourceNodeIsExactBlockPosition cross)
        (cong (transitionCount (traceBeforeBlock block) +) (sym atPosition))))
