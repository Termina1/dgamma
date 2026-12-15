module DGamma.R277GapInRightExterior

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.R264DropAtJoin
import DGamma.R264DropTape

%default total
%unbound_implicits off

||| A native member of the actual gap lies in the early block's own
||| exterior. The two tape decompositions are dropped at the literal common
||| prefix and the membership is transported through dependent suffix identity.
public export
0 r277GapInRightExterior :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightActor, leftActor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightActor tape) ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftActor tape) ->
  (ordered : BlockBefore name key world error value nameEq keyEq tape rightActor leftActor right left) ->
  {before, afterState : SystemState name key value world error} -> (edge : Transition before afterState) ->
  OccursIn edge (betweenBlocks ordered) -> OccursIn edge (traceAfterBlock right)
r277GapInRightExterior {tape} right left ordered edge there =
  replace {p = \(_ ** suffix) => OccursIn edge suffix} suffixIdentity
    (appendLeftOccurrenceEmbedding (betweenBlocks ordered) later edge there)
  where
    0 front : Transitions first (blockEnd right)
    front = appendTransitions (traceBeforeBlock right) (actorBlockTrace right)

    0 later : Transitions (blockPreStart left) last
    later = appendTransitions (actorBlockTrace left) (traceAfterBlock left)

    0 gapSplit : appendTransitions front (appendTransitions (betweenBlocks ordered) later) = tape
    gapSplit = trans (appendTransitionsAssociative (traceBeforeBlock right) (actorBlockTrace right)
      (appendTransitions (betweenBlocks ordered) later)) (o19ActualBlockSpines right left ordered)

    0 exteriorSplit : appendTransitions front (traceAfterBlock right) = tape
    exteriorSplit = trans (appendTransitionsAssociative (traceBeforeBlock right) (actorBlockTrace right) (traceAfterBlock right))
      (blockDecomposition right)

    0 suffixIdentity : the (cut : SystemState name key value world error ** Transitions cut last)
        (blockEnd right ** appendTransitions (betweenBlocks ordered) later) = (blockEnd right ** traceAfterBlock right)
    suffixIdentity = trans (sym (r264DropAtJoin front (appendTransitions (betweenBlocks ordered) later)))
      (trans (cong (r264DropTape (transitionCount front)) (trans gapSplit (sym exteriorSplit)))
        (r264DropAtJoin front (traceAfterBlock right)))
