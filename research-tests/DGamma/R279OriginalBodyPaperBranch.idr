module DGamma.R279OriginalBodyPaperBranch

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19PaperBranchCompletenessSpike
import DGamma.R278ExactOccurrenceSplit
import DGamma.R278SourceSplitAtBodyCut
import DGamma.R279BodyLifecycleOwner

%default total
%unbound_implicits off

||| Produce the paper activation branch on this edge, using the original
||| aligned suffix through final Active. No whole-body legacy shape is used.
public export
0 r279OriginalBodyPaperBranch :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, forbidden : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner source) ->
  AlignedTransitions name key world error value nameEq keyEq source ->
  (edge : Transition before afterState) -> OccursIn edge (blockBody block) ->
  isLifecycleAction (transitionAction edge) = True -> PaperActivationStep edge
r279OriginalBodyPaperBranch nameEq keyEq owner forbidden source block aligned edge member life =
  case r278ExactOccurrenceSplit edge (blockBody block) member of
    (earlier ** later ** exact) =>
      readCut (appendTransitions (prefixToBlockOpening block) earlier)
        (appendTransitions later (traceAfterBlock block)) (r278SourceSplitAtBodyCut block edge earlier later exact)
  where
    0 readCut : (front : Transitions first before) -> (suffix : Transitions afterState last) ->
      appendTransitions front (MoreTransitions edge suffix) = source -> PaperActivationStep edge
    readCut front suffix split =
      o19OriginalPaperBranch nameEq keyEq owner forbidden source block
        (MkLocatedActionOccurrence before afterState front edge suffix Refl split)
        (ExpandedLegacy (BlockOwnLifecycle life
          (trans (sym (o19TransitionActorOwner edge)) (r279BodyLifecycleOwner block edge member life))))
        (snd (alignedAppendSplit front (MoreTransitions edge suffix)
          (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned))) life
