module DGamma.L2R108OriginalWord

import Data.DPair
import Data.List
import DGamma.Calculus
import DGamma.L2R75NativeRequests
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketExpectedTag
import DGamma.L2R101RequestHead
import DGamma.L2R108ChosenAction
import DGamma.L2R108ChosenOp
import DGamma.L2R108ChosenOpExact
import DGamma.L2R108ChosenPayload
import DGamma.L2R108ChosenCell
import DGamma.L2R108OriginalCells
import DGamma.L2R108EmptyPayload
import DGamma.L2R108CellLabel
import DGamma.L2R108OldRequestWord

%default total
%unbound_implicits off

||| Produce the old request word and empty payload of these exact cells.
export
originalWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner, child : name} -> {0 a, z : SystemState name key value world error} ->
  {0 tape : Transitions a z} -> OriginalCells owner child tape ->
  Subset (Component key value world error) (\comp =>
    (nativeRequests tape = oldRequestWord owner child comp, EmptyPayload comp))
originalWord {owner} {child} (FiveCells a b c d e z ins begin finish retire remove insSeen beginSeen finishSeen retireSeen removeSeen) =
  case cellBirthLabel (actionForm insSeen) (emptyPayload insSeen) of
    Element comp info => Element comp (word comp (fst info), snd info)
  where
    0 prepend : {0 p, q, r : SystemState name key value world error} ->
      (edge : Transition p q) -> (tail : Transitions q r) ->
      {0 head : (Action name key value world error, RuleTag)} ->
      {0 rest : List (Action name key value world error, RuleTag)} ->
      (0 atHead : (transitionAction edge, transitionTag edge) = head) ->
      (0 atTail : nativeRequests tail = rest) -> nativeRequests (MoreTransitions edge tail) = head :: rest
    prepend edge tail atHead atTail = trans (requestHead edge tail) (cong2 (::) atHead atTail)

    0 removeOp : {0 op : Action name key value world error} -> ChosenAction owner child ChildRemove op -> op = ORemove child
    removeOp ChosenRemove = Refl
    0 retireOp : {0 op : Action name key value world error} -> ChosenAction owner child ChildRetire op -> op = ORetire child
    retireOp ChosenRetire = Refl
    0 finishOp : {0 op : Action name key value world error} -> ChosenAction owner child OwnerFinish op -> op = LAdvance owner
    finishOp ChosenFinish = Refl
    0 beginOp : {0 op : Action name key value world error} -> ChosenAction owner child OwnerBegin op -> op = LBegin owner
    beginOp ChosenBegin = Refl

    0 word : (comp : Component key value world error) ->
      (0 label : transitionAction ins = OInsert child (ChildOf owner) comp) ->
      nativeRequests (MoreTransitions ins (MoreTransitions begin (MoreTransitions finish
        (MoreTransitions retire (MoreTransitions remove NoTransitions))))) = oldRequestWord owner child comp
    word comp label = prepend ins (MoreTransitions begin (MoreTransitions finish (MoreTransitions retire (MoreTransitions remove NoTransitions))))
      (cong2 (,) label (tagMatch insSeen))
      (prepend begin (MoreTransitions finish (MoreTransitions retire (MoreTransitions remove NoTransitions)))
        (cong2 (,) (beginOp (actionForm beginSeen)) (tagMatch beginSeen))
        (prepend finish (MoreTransitions retire (MoreTransitions remove NoTransitions))
          (cong2 (,) (finishOp (actionForm finishSeen)) (tagMatch finishSeen))
          (prepend retire (MoreTransitions remove NoTransitions)
            (cong2 (,) (retireOp (actionForm retireSeen)) (tagMatch retireSeen))
            (prepend remove NoTransitions (cong2 (,) (removeOp (actionForm removeSeen)) (tagMatch removeSeen)) Refl))))
