module DGamma.R247ThirdWindowNoNeighborBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.R240SealedHead
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R245ThirdFinishHead
import DGamma.R247PaperActivationLifecycle
import DGamma.R247ExactLifecycleMark
import DGamma.R247LifecycleMark
import DGamma.R247LifecycleSandwichObstruction
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic third result interposes an owned activation between the
||| foreign neighbor's native Begin and Finish. It cannot itself have the
||| full located neighbor block; this is not a failure of a fourth swap.
public export
0 r247ThirdWindowNoNeighborBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {owner, actor, root : name} -> {component : Component key value world error} ->
  (reached : Transitions initial reachedEnd) ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component reached) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  transitionActor (ownerTerminal (terminalBoundary node)) = owner -> Not (actor = owner) ->
  Not (LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor (swappedTrace (terminalResult node)))
r247ThirdWindowNoNeighborBlock {nameEq} {earlier} {actor} reached segments node terminalOwner different =
  case r245ThirdFinishHead reached segments node of
    (view ** (finishAction, _)) => r247LifecycleSandwichObstruction
      (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
      (movedRight (terminalDiamond node)) (movedLeft (terminalDiamond node)) (suffixHead view) (suffixRest view)
      (trans (cong (\remaining => appendTransitions (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))
        (MoreTransitions (movedRight (terminalDiamond node)) (MoreTransitions (movedLeft (terminalDiamond node)) remaining))) (suffixSplit view))
        (sym (swappedDecomposition (terminalResult node))))
      (owned (movedRight (terminalDiamond node)) (LBegin actor)
        (trans (movedRightAction (terminalDiamond node)) (segmentOpeningAction segments)) Refl Refl)
      (snd (r247ExactLifecycleMark nameEq actor (movedLeft (terminalDiamond node))
        (trans (cong isLifecycleAction (movedLeftAction (terminalDiamond node))) (r247PaperActivationLifecycle (terminalPaper node))))
        (\same => different (trans (sym same) (trans (o19TransitionActorOwner (movedLeft (terminalDiamond node)))
          (trans (cong actionOwner (movedLeftAction (terminalDiamond node)))
            (trans (sym (o19TransitionActorOwner (ownerTerminal (terminalBoundary node)))) terminalOwner))))))
      (owned (suffixHead view) (LAdvance actor) finishAction Refl Refl)
  where
    0 owned : {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
      (label : Action name key value world error) -> transitionAction edge = label ->
      isLifecycleAction label = True -> actionOwner label = actor -> r247LifecycleMark nameEq actor edge = Just True
    owned edge label exact lifecycle ownerExact =
      fst (r247ExactLifecycleMark nameEq actor edge (trans (cong isLifecycleAction exact) lifecycle))
        (trans (o19TransitionActorOwner edge) (trans (cong actionOwner exact) ownerExact))
