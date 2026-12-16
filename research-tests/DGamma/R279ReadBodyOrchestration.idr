module DGamma.R279ReadBodyOrchestration

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R264LocatedBodyAlignment
import DGamma.R264ReadBundle
import DGamma.R277SourceRightCut
import DGamma.R278PartitionOccurrence
import DGamma.R279ReadCoreOrchestration
import DGamma.R279ReadBundleOrchestration
import DGamma.R279BodyOrchestrationAt

%default total
%unbound_implicits off

||| Partition the actual original occurrence at its native core/bundle
||| boundary and use checked alignment of the corresponding original part.
public export
0 r279ReadBodyOrchestration :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {source : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody block) ->
  isLifecycleAction (transitionAction edge) = False -> R279BodyOrchestrationAt block edge
r279ReadBodyOrchestration nameEq keyEq owner block aligned edge member nonLife =
  case r277SourceRightCut block of
    (end ** core ** tail ** (bodyExact, grammar, ordered)) =>
      case alignedAppendSplit core tail (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym bodyExact) (r264LocatedBodyAlignment block aligned)) of
        (coreAligned, tailAligned) =>
          case r278PartitionOccurrence core tail edge (replace {p = OccursIn edge} (sym bodyExact) member) of
            Left inCore => MkR279BodyOrchestrationAt end core tail bodyExact grammar ordered
              (Left (inCore, r279ReadCoreOrchestration nameEq keyEq owner coreAligned grammar inCore nonLife))
            Right inTail => MkR279BodyOrchestrationAt end core tail bodyExact grammar ordered
              (Right (inTail, r279ReadBundleOrchestration [] (r264ReadBundle nameEq keyEq tailAligned ordered) inTail))
