module DGamma.R280LeftNextCell

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R278ExactOccurrenceSplit
import DGamma.R279BodyOrchestrationAt

%default total
%unbound_implicits off

||| Source half of a left-oriented local route. Both physical occurrences
||| are fixed as indices, not recovered by comparing actions or names. A
||| left refusal is orchestration; the opposite cell chooses O/A or O/O.
||| These separate original cuts do not constitute a reached adjacent pair.
public export
record R280LeftNextCell
  {name, key, world, error : Type} {value : key -> Type}
  {nameEq : DecEq name} {keyEq : DecEq key} {leftOwner, rightOwner : name}
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error}
  {source : Transitions first sourceLast}
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source)
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source)
  (leftCell : Transition l0 l1) (rightCell : Transition r0 r1)
  (leftMember : OccursIn leftCell (blockBody leftBlock))
  (rightMember : OccursIn rightCell (actorBlockTrace rightBlock)) where
  constructor MkR280LeftNextCell
  0 retainedRefusal : Not (transitionAction leftCell = LAdvance leftOwner,
    Either (transitionTag leftCell = LIterTag) (transitionTag leftCell = LFinishTag))
  0 originalLeftRole : R279BodyOrchestrationAt leftBlock leftCell
  0 originalRightRole : Either (R279BodyOrchestrationAt rightBlock rightCell)
    (PaperActivationStep rightCell, transitionActor rightCell = rightOwner)
  0 leftNativeCut : (earlier : Transitions (blockStart leftBlock) l0 ** later : Transitions l1 (blockEnd leftBlock) **
    appendTransitions earlier (MoreTransitions leftCell later) = blockBody leftBlock)
  0 rightNativeCut : (earlier : Transitions (blockPreStart rightBlock) r0 ** later : Transitions r1 (blockEnd rightBlock) **
    appendTransitions earlier (MoreTransitions rightCell later) = actorBlockTrace rightBlock)
  0 leftCutFromOccurrence : leftNativeCut = r278ExactOccurrenceSplit leftCell (blockBody leftBlock) leftMember
  0 rightCutFromOccurrence : rightNativeCut = r278ExactOccurrenceSplit rightCell (actorBlockTrace rightBlock) rightMember
