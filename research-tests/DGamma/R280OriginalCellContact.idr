module DGamma.R280OriginalCellContact

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R280LeftNextCell

%default total
%unbound_implicits off

||| Contact on the original full tape, measured from the two literal cuts.
||| The shared state and suffix are identified dependently, so an interpreter
||| can use the native right edge, not a row with an equal action or tag.
public export
record R280OriginalCellContact
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key} {leftOwner, rightOwner : name}
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error}
  {source : Transitions first sourceLast}
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source}
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source}
  {leftCell : Transition l0 l1} {rightCell : Transition r0 r1}
  {leftMember : OccursIn leftCell (blockBody leftBlock)}
  {rightMember : OccursIn rightCell (actorBlockTrace rightBlock)}
  (route : R280LeftNextCell leftBlock rightBlock leftCell rightCell leftMember rightMember) where
  constructor MkR280OriginalCellContact
  0 fullLeftSplit : appendTransitions (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route)))
    (MoreTransitions leftCell (appendTransitions (fst (snd (leftNativeCut route))) (traceAfterBlock leftBlock))) = source
  0 fullRightSplit : appendTransitions (appendTransitions (traceBeforeBlock rightBlock) (fst (rightNativeCut route)))
    (MoreTransitions rightCell (appendTransitions (fst (snd (rightNativeCut route))) (traceAfterBlock rightBlock))) = source
  0 fullMeasuredContact : S (transitionCount (appendTransitions (prefixToBlockOpening leftBlock) (fst (leftNativeCut route)))) =
    transitionCount (appendTransitions (traceBeforeBlock rightBlock) (fst (rightNativeCut route)))
  0 matchingDependentTail :
    (the (cut : SystemState name key value world error ** Transitions cut sourceLast)
      (l1 ** appendTransitions (fst (snd (leftNativeCut route))) (traceAfterBlock leftBlock))) =
    (r0 ** MoreTransitions rightCell (appendTransitions (fst (snd (rightNativeCut route))) (traceAfterBlock rightBlock)))
