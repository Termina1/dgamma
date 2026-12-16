module DGamma.R290ReadMeasuredOrchestration

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R264LocatedBodyAlignment
import DGamma.R264ReadBundle
import DGamma.R277SourceRightCut
import DGamma.R278PartitionOccurrence
import DGamma.R279BodyOrchestrationAt
import DGamma.R279ReadCoreOrchestration
import DGamma.R279ReadBundleOrchestration
import DGamma.R285OriginalRoleHit
import DGamma.R290MemberPosition
import DGamma.R290OriginalRolePosition
import DGamma.R290PartitionMemberPosition

%default total
%unbound_implicits off

||| Produce the native orchestration role at an original body incidence
||| together with its absolute source coordinate. The constructor uses
||| the exact partition of that incidence, not a row at a guessed slot.
public export
0 r290ReadMeasuredOrchestration :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, sourceLast, a, b : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (edge : Transition a b) -> (member : OccursIn edge (blockBody block)) ->
  isLifecycleAction (transitionAction edge) = False ->
  (role : R279BodyOrchestrationAt block edge ** locatedActionOrdinal (r285OriginalRoleHit role) =
    transitionCount (prefixToBlockOpening block) + r290MemberPosition member)
r290ReadMeasuredOrchestration {name} {key} {world} {error} {value}
    nameEq keyEq owner block aligned edge member nonlife =
  case r277SourceRightCut block of
    (end ** core ** bundle ** (bodyExact, grammar, ordered)) =>
      case alignedAppendSplit core bundle (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym bodyExact) (r264LocatedBodyAlignment block aligned)) of
        (coreAligned, bundleAligned) =>
          join end core bundle bodyExact grammar ordered coreAligned bundleAligned
  where
    0 movedPosition : (body : Transitions (blockStart block) (blockEnd block)) ->
      (0 exact : body = blockBody block) ->
      r290MemberPosition (replace {p = OccursIn edge} (sym exact) member) = r290MemberPosition member
    movedPosition _ Refl = Refl

    0 join : (end : SystemState name key value world error) ->
      (core : Transitions (blockStart block) end) -> (bundle : Transitions end (blockEnd block)) ->
      (0 bodyExact : appendTransitions core bundle = blockBody block) ->
      ActorLifecycleCore nameEq owner core -> OrderedForcedRootBundle nameEq owner core [] bundle ->
      AlignedTransitions name key world error value nameEq keyEq core ->
      AlignedTransitions name key world error value nameEq keyEq bundle ->
      (role : R279BodyOrchestrationAt block edge ** locatedActionOrdinal (r285OriginalRoleHit role) =
        transitionCount (prefixToBlockOpening block) + r290MemberPosition member)
    join end core bundle bodyExact grammar ordered coreAligned bundleAligned =
      place (r278PartitionOccurrence core bundle edge (replace {p = OccursIn edge} (sym bodyExact) member))
        (trans (sym (movedPosition (appendTransitions core bundle) bodyExact))
          (r290PartitionMemberPosition core bundle edge (replace {p = OccursIn edge} (sym bodyExact) member)))
      where
        0 place : (observed : Either (OccursIn edge core) (OccursIn edge bundle)) ->
          r290MemberPosition member = either r290MemberPosition (\there => transitionCount core + r290MemberPosition there) observed ->
          (role : R279BodyOrchestrationAt block edge ** locatedActionOrdinal (r285OriginalRoleHit role) =
            transitionCount (prefixToBlockOpening block) + r290MemberPosition member)
        place (Left inCore) position =
          (coreRole inCore ** trans (r290OriginalRolePosition (coreRole inCore))
            (cong (transitionCount (prefixToBlockOpening block) +) (sym position)))
          where
            0 coreRole : OccursIn edge core -> R279BodyOrchestrationAt block edge
            coreRole actual = MkR279BodyOrchestrationAt end core bundle bodyExact grammar ordered
              (Left (actual, r279ReadCoreOrchestration nameEq keyEq owner coreAligned grammar actual nonlife))
        place (Right inBundle) position =
          (bundleRole inBundle ** trans (r290OriginalRolePosition (bundleRole inBundle))
            (cong (transitionCount (prefixToBlockOpening block) +) (sym position)))
          where
            0 bundleRole : OccursIn edge bundle -> R279BodyOrchestrationAt block edge
            bundleRole actual = MkR279BodyOrchestrationAt end core bundle bodyExact grammar ordered
              (Right (actual, r279ReadBundleOrchestration [] (r264ReadBundle nameEq keyEq bundleAligned ordered) actual))
