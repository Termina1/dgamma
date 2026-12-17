module DGamma.R254CrossingSourceMember

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R254CrossingBlockOccurrence
import DGamma.R254SourceEdgeInBlock
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The edge carried by replay's actual original occurrence belongs to the
||| exact selected source block. Both witnesses use the same physical cell.
public export
0 r254CrossingSourceMember :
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
  OccursIn (locatedTransition (replayActionOrigin origins (currentNodeOccurrence cross))) (actorBlockTrace block)
r254CrossingSourceMember {origins} block position bound {label} cross =
  case r254CrossingBlockOccurrence block position bound cross of
    (local ** (atPosition, absolute)) => r254SourceEdgeInBlock block
      (replayActionOrigin origins (currentNodeOccurrence cross)) position (MkO19OccurrenceAt label local atPosition)
      (trans absolute (cong (transitionCount (traceBeforeBlock block) +) atPosition))
