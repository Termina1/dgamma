module DGamma.L2R51PrefixAlignment

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Num
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native

%default total
%unbound_implicits off

||| Align the physical ten-edge source prefix, including all three
||| Parent0 advances and the actual registrations between them.
export
0 alignedSiblingPrefix : AlignedTransitions Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) siblingPrefix
alignedSiblingPrefix = extend 0 _ (extend 1 _ (extend 2 _ (extend 3 _ (extend 4 _
  (extend 5 _ (extend 6 _ (extend 7 _ (extend 8 _ (extend 9 NoTransitions AlignedEnd)))))))))
  where
    0 readCheck : {0 before, after : SystemState Nat Bool (\key => Unit) Unit String} -> (edge : Transition before after) ->
      case edge of Fired n k action tag _ => checkedApplyAction @{n} @{k} action before = Just (tag, after)
    readCheck (Fired _ _ _ _ checked) = checked
    0 extend : (slot : Fin 10) -> {0 last : SystemState Nat Bool (\key => Unit) Unit String} ->
      (future : Transitions (siblingState (S (finToNat slot))) last) ->
      AlignedTransitions Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) future ->
      AlignedTransitions Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        (MoreTransitions (siblingEdge slot) future)
    extend 0 future aligned = AlignedStep (siblingAction 0) (siblingRule 0) (readCheck (siblingEdge 0)) future aligned
    extend 1 future aligned = AlignedStep (siblingAction 1) (siblingRule 1) (readCheck (siblingEdge 1)) future aligned
    extend 2 future aligned = AlignedStep (siblingAction 2) (siblingRule 2) (readCheck (siblingEdge 2)) future aligned
    extend 3 future aligned = AlignedStep (siblingAction 3) (siblingRule 3) (readCheck (siblingEdge 3)) future aligned
    extend 4 future aligned = AlignedStep (siblingAction 4) (siblingRule 4) (readCheck (siblingEdge 4)) future aligned
    extend 5 future aligned = AlignedStep (siblingAction 5) (siblingRule 5) (readCheck (siblingEdge 5)) future aligned
    extend 6 future aligned = AlignedStep (siblingAction 6) (siblingRule 6) (readCheck (siblingEdge 6)) future aligned
    extend 7 future aligned = AlignedStep (siblingAction 7) (siblingRule 7) (readCheck (siblingEdge 7)) future aligned
    extend 8 future aligned = AlignedStep (siblingAction 8) (siblingRule 8) (readCheck (siblingEdge 8)) future aligned
    extend 9 future aligned = AlignedStep (siblingAction 9) (siblingRule 9) (readCheck (siblingEdge 9)) future aligned
